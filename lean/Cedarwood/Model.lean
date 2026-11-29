/-
# Executable model of cedarwood

A purely functional transcription of the trie in `src/lib.rs`, one definition per Rust function,
in the same order of reads and writes. Both layouts are modelled; `Cedar.reduced` selects the
`reduced-trie` code paths that Rust selects with `#[cfg(feature = "reduced-trie")]`.

Modelling conventions (see `docs/verification.md` for why they are sound):

* Rust's `i32`/`i16` fields are mathematical integers (`Int`), byte labels are `Nat`s below 256 and
  `usize` sizes are `Nat`s. `ixor` is two's-complement XOR, so it agrees with `i32 ^ i32`.
* `x as usize` is `Int.toNat`, which differs from Rust only for negative `x`. Rust would index out
  of bounds there; the invariants proved in `Cedarwood/Safety.lean` exclude it on every path the
  theorems cover, and the differential test observes that it never happens on the paths they do
  not cover.
* Array reads are total (`getD`) and writes outside the array are ignored, for the same reason.
* Every loop over a linked structure carries an explicit fuel bound that is larger than the
  structure (256 labels in a sibling chain, `size` slots in a parent path, `blocks.size` blocks in
  a block list), so the bound is never reached on well-formed states.
-/

namespace Cedarwood

/-! ## Arithmetic -/

/-- Two's-complement XOR on unbounded integers. On `i32` inputs it is Rust's `i32 ^ i32`. -/
def ixor : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

/-- Rust's `x as u8`: the low eight bits of a two's-complement integer. -/
def toU8 (x : Int) : Nat := (x % 256).toNat

/-- The smallest value accepted by `Cedar::update`. -/
def MIN_VALUE : Int := 0
/-- The largest value accepted by `Cedar::update` (`i32::MAX - 2`). -/
def MAX_VALUE : Int := 2147483645
/-- `CEDAR_VALUE_LIMIT`, the reduced layout's "allocated but no value yet" sentinel. -/
def VALUE_LIMIT : Int := 2147483646
/-- `CEDAR_NO_VALUE`, returned by `find` for a node without a terminal. -/
def NO_VALUE : Int := -1

/-! ## State -/

/-- A double-array slot: `base_` and `check` of `struct Node`. -/
structure Node where
  base : Int
  check : Int
deriving Repr, BEq, Inhabited, DecidableEq

/-- `struct NInfo`: first-child label and next-sibling label of a slot. -/
structure NInfo where
  sibling : Nat
  child : Nat
deriving Repr, BEq, Inhabited, DecidableEq

/-- `struct Block`: free-slot bookkeeping of one 256-slot block. -/
structure Block where
  prev : Int
  next : Int
  num : Int
  reject : Int
  trial : Int
  eHead : Int
deriving Repr, BEq, DecidableEq

/-- `Block::new()`. -/
def Block.new : Block := ⟨0, 0, 256, 257, 0, 0⟩

instance : Inhabited Block := ⟨Block.new⟩

/-- The three block lists. -/
inductive BlockType
  | opened
  | closed
  | full
deriving Repr, BEq, DecidableEq

/-- `struct Cedar`, plus the compile-time layout as a field. -/
structure Cedar where
  reduced : Bool
  array : Array Node
  ninfos : Array NInfo
  blocks : Array Block
  reject : Array Int
  headFull : Int
  headClosed : Int
  headOpen : Int
  capacity : Nat
  size : Nat
  entries : Nat
  ordered : Bool
  maxTrial : Int

namespace Cedar

/-! ## Reads and writes -/

section Access
variable (s : Cedar)

/-- `self.array[i]`. -/
@[inline] def node (i : Nat) : Node := s.array.getD i default
/-- `self.n_infos[i]`. -/
@[inline] def info (i : Nat) : NInfo := s.ninfos.getD i default
/-- `self.blocks[i]`. -/
@[inline] def blk (i : Nat) : Block := s.blocks.getD i Block.new
/-- `self.reject[i]`. -/
@[inline] def rej (i : Nat) : Int := s.reject.getD i 0

/-- `Node::base()`: the logical base, decoded from `base_` in the reduced layout. -/
@[inline] def baseOf (i : Nat) : Int :=
  if s.reduced then -((s.node i).base + 1) else (s.node i).base

@[inline] def setNode (i : Nat) (n : Node) : Cedar := { s with array := s.array.setIfInBounds i n }
@[inline] def setBase (i : Nat) (b : Int) : Cedar := s.setNode i { s.node i with base := b }
@[inline] def setCheck (i : Nat) (c : Int) : Cedar := s.setNode i { s.node i with check := c }
@[inline] def setInfo (i : Nat) (n : NInfo) : Cedar := { s with ninfos := s.ninfos.setIfInBounds i n }
@[inline] def setSibling (i : Nat) (v : Nat) : Cedar := s.setInfo i { s.info i with sibling := v }
@[inline] def setChild (i : Nat) (v : Nat) : Cedar := s.setInfo i { s.info i with child := v }
@[inline] def setBlk (i : Nat) (b : Block) : Cedar := { s with blocks := s.blocks.setIfInBounds i b }
@[inline] def modBlk (i : Nat) (f : Block → Block) : Cedar := s.setBlk i (f (s.blk i))
@[inline] def setRej (i : Nat) (v : Int) : Cedar := { s with reject := s.reject.setIfInBounds i v }

/-- The head of a block list. -/
def head : BlockType → Int
  | .opened => s.headOpen
  | .closed => s.headClosed
  | .full => s.headFull

/-- Overwrite the head of a block list. -/
def setHead : BlockType → Int → Cedar
  | .opened, v => { s with headOpen := v }
  | .closed, v => { s with headClosed := v }
  | .full, v => { s with headFull := v }

end Access

/-! ## Construction (`Cedar::with_config`) -/

/-- Slot `i` of the initial block: the root, or a member of the cyclic free list `1 → … → 255`. -/
def initialNode (reduced : Bool) (i : Nat) : Node :=
  if i = 0 then
    if reduced then ⟨-1, -1⟩ else ⟨0, -1⟩
  else
    ⟨-(((i + 253) % 255 + 1 : Nat) : Int), -((i % 255 + 1 : Nat) : Int)⟩

/-- `Cedar::with_config(ordered, max_trial)`. -/
def empty (reduced ordered : Bool) (maxTrial : Int) : Cedar where
  reduced := reduced
  array := Array.ofFn (n := 256) fun i => initialNode reduced i.val
  ninfos := Array.replicate 256 default
  blocks := #[{ Block.new with eHead := 1 }]
  reject := Array.ofFn (n := 257) fun i => ((i.val + 1 : Nat) : Int)
  headFull := 0
  headClosed := 0
  headOpen := 0
  capacity := 256
  size := 256
  entries := 0
  ordered := ordered
  maxTrial := maxTrial

/-! ## Block lists -/

section Blocks
variable (s : Cedar)

/-- `pop_block`. -/
def popBlock (idx : Int) (frm : BlockType) (last : Bool) : Cedar :=
  if last then s.setHead frm 0
  else
    let bPrev := (s.blk idx.toNat).prev
    let bNext := (s.blk idx.toNat).next
    let s := s.modBlk bPrev.toNat fun b => { b with next := bNext }
    let s := s.modBlk bNext.toNat fun b => { b with prev := bPrev }
    if idx == s.head frm then s.setHead frm bNext else s

/-- `push_block`. -/
def pushBlock (idx : Int) (to : BlockType) (empty : Bool) : Cedar :=
  if empty then
    let s := s.modBlk idx.toNat fun b => { b with next := idx }
    let s := s.modBlk idx.toNat fun b => { b with prev := idx }
    s.setHead to idx
  else
    let h := s.head to
    let s := s.modBlk idx.toNat fun b => { b with prev := (s.blk h.toNat).prev }
    let s := s.modBlk idx.toNat fun b => { b with next := h }
    let t := (s.blk h.toNat).prev
    let s := s.modBlk t.toNat fun b => { b with next := idx }
    let s := s.modBlk h.toNat fun b => { b with prev := idx }
    s.setHead to idx

/-- `transfer_block`. The caller evaluates `to_block_empty` before the transfer, as in Rust. -/
def transferBlock (idx : Int) (frm to : BlockType) (toBlockEmpty : Bool) : Cedar :=
  let isLast := idx == (s.blk idx.toNat).next
  let isEmpty := toBlockEmpty && (s.blk idx.toNat).num != 0
  (s.popBlock idx frm isLast).pushBlock idx to isEmpty

/-- Node `j` (`0 ≤ j < 256`) of a block that starts at slot `start`: the cyclic free list
`start → start + 1 → … → start + 255 → start` that `add_block` writes. -/
def freshNode (start j : Nat) : Node :=
  ⟨-((start + (j + 255) % 256 : Nat) : Int), -((start + (j + 1) % 256 : Nat) : Int)⟩

/-- Writes `freshNode start j` for `j < n`. -/
def initBlock (start : Nat) : Nat → Cedar → Cedar
  | 0, s => s
  | n + 1, s => (initBlock start n s).setNode (start + n) (freshNode start n)

/-- `add_block`: append a fresh block, doubling the vectors when they are full. -/
def addBlock : Cedar × Int :=
  let s :=
    if s.size == s.capacity then
      let cap := s.capacity + s.capacity
      { s with
        capacity := cap
        array := s.array ++ Array.replicate (cap - s.array.size) default
        ninfos := s.ninfos ++ Array.replicate (cap - s.ninfos.size) default
        blocks := s.blocks ++ Array.replicate (cap / 256 - s.blocks.size) Block.new }
    else s
  let sz := s.size
  let s := s.modBlk (sz / 256) fun b => { b with eHead := sz }
  let s := initBlock sz 256 s
  let isEmpty := s.headOpen == 0
  let s := s.pushBlock (sz / 256 : Nat) .opened isEmpty
  let s := { s with size := sz + 256 }
  (s, ((sz + 256) / 256 - 1 : Nat))

end Blocks

/-! ## Free slots -/

section Slots
variable (s : Cedar)

/-- `find_place`: the slot to use when a single free slot is needed. -/
def findPlace : Cedar × Int :=
  if s.headClosed != 0 then (s, (s.blk s.headClosed.toNat).eHead)
  else if s.headOpen != 0 then (s, (s.blk s.headOpen.toNat).eHead)
  else
    let (s, b) := s.addBlock
    (s, b * 256)

/-- `pop_e_node(base, label, from)`: claim slot `base ^ label` (or a `find_place` slot when the
parent has no base yet) as a child of `from`. -/
def popENode (base : Int) (label : Nat) (frm : Int) : Cedar × Int :=
  let (s, e) := if base < 0 then s.findPlace else (s, ixor base label)
  let i := e / 256
  let nBase := (s.node e.toNat).base
  let nCheck := (s.node e.toNat).check
  let s := s.modBlk i.toNat fun b => { b with num := b.num - 1 }
  let s :=
    if (s.blk i.toNat).num == (if i == 0 then 1 else 0) then
      if i != 0 then s.transferBlock i .closed .full (s.headFull == 0) else s
    else
      let s := s.setCheck (-nBase).toNat nCheck
      let s := s.setBase (-nCheck).toNat nBase
      let s :=
        if e == (s.blk i.toNat).eHead then s.modBlk i.toNat fun b => { b with eHead := -nCheck }
        else s
      if i != 0 && (s.blk i.toNat).num == 1 && (s.blk i.toNat).trial != s.maxTrial then
        s.transferBlock i .opened .closed (s.headClosed == 0)
      else s
  let s :=
    if s.reduced then
      let s := s.setBase e.toNat VALUE_LIMIT
      let s := s.setCheck e.toNat frm
      if base < 0 then s.setBase frm.toNat (-(ixor e label) - 1) else s
    else
      let s := s.setBase e.toNat (if label != 0 then -1 else 0)
      let s := s.setCheck e.toNat frm
      if base < 0 then s.setBase frm.toNat (ixor e label) else s
  (s, e)

/-- `push_e_node(e)`: return slot `e` to its block's free list. -/
def pushENode (e : Int) : Cedar :=
  let i := e / 256
  let s := s.modBlk i.toNat fun b => { b with num := b.num + 1 }
  let s :=
    if (s.blk i.toNat).num == 1 + (if i == 0 then 1 else 0) then
      let s := s.modBlk i.toNat fun b => { b with eHead := e }
      let s := s.setNode e.toNat ⟨-e, -e⟩
      if i != 0 then s.transferBlock i .full .closed (s.headClosed == 0) else s
    else
      let prev := (s.blk i.toNat).eHead
      let next := -(s.node prev.toNat).check
      let s := s.setNode e.toNat ⟨-prev, -next⟩
      let s := s.setCheck prev.toNat (-e)
      let s := s.setBase next.toNat (-e)
      let s :=
        if (s.blk i.toNat).num == 2 || (s.blk i.toNat).trial == s.maxTrial then
          if i != 0 then s.transferBlock i .closed .opened (s.headOpen == 0) else s
        else s
      s.modBlk i.toNat fun b => { b with trial := 0 }
  let num := (s.blk i.toNat).num
  let s :=
    if (s.blk i.toNat).reject < s.rej num.toNat then
      s.modBlk i.toNat fun b => { b with reject := s.rej num.toNat }
    else s
  s.setInfo e.toNat default

/-- `true` when every slot `base ^ c` for `c ∈ cs` is free. -/
def allFree (base : Int) : List Nat → Bool
  | [] => true
  | c :: cs => decide ((s.node (ixor base c).toNat).check < 0) && allFree base cs

/-- The inner loop of `find_places`: walk the free cycle of a block from `e`. -/
def scanFree (c0 : Nat) (rest : List Nat) (eHead : Int) : Nat → Int → Option Int
  | 0, _ => none
  | fuel + 1, e =>
    if s.allFree (ixor e c0) rest then some e
    else
      let e' := -(s.node e.toNat).check
      if e' == eHead then none else scanFree c0 rest eHead fuel e'

end Slots

/-- The outer loop of `find_places`: walk the open block list from `idx` until `bz`. -/
def findPlacesLoop (child : List Nat) (nc bz : Int) : Nat → Cedar → Int → Cedar × Option Int
  | 0, s, _ => (s, none)
  | fuel + 1, s, idx =>
    let b := s.blk idx.toNat
    let found :=
      if b.num ≥ nc && nc < b.reject then
        match child with
        | c0 :: rest => s.scanFree c0 rest b.eHead 257 b.eHead
        | [] => none
      else none
    match found with
    | some e => (s.modBlk idx.toNat fun b => { b with eHead := e }, some e)
    | none =>
      let s := s.modBlk idx.toNat fun b => { b with reject := nc }
      let num := (s.blk idx.toNat).num
      let s :=
        if (s.blk idx.toNat).reject < s.rej num.toNat then s.setRej num.toNat (s.blk idx.toNat).reject
        else s
      let idx' := (s.blk idx.toNat).next
      let s := s.modBlk idx.toNat fun b => { b with trial := b.trial + 1 }
      let s :=
        if (s.blk idx.toNat).trial == s.maxTrial then
          s.transferBlock idx .opened .closed (s.headClosed == 0)
        else s
      if idx == bz then (s, none) else findPlacesLoop child nc bz fuel s idx'

/-- `find_places(child)`: a slot `e` such that every `e ^ child[0] ^ c` is free. -/
def findPlaces (s : Cedar) (child : List Nat) : Cedar × Int :=
  let (s, r) :=
    if s.headOpen != 0 then
      let bz := (s.blk s.headOpen.toNat).prev
      findPlacesLoop child child.length bz (s.blocks.size + 1) s s.headOpen
    else (s, none)
  match r with
  | some e => (s, e)
  | none =>
    let (s, b) := s.addBlock
    (s, b * 256)

/-! ## Sibling chains -/

/-- A label field that `push_sibling` / `pop_sibling` can point at: a node's `child` field or a
node's `sibling` field (Rust uses `&mut u8`). -/
inductive Link
  | child (p : Nat)
  | sib (i : Nat)
deriving Repr, BEq, DecidableEq

section Siblings
variable (s : Cedar)

def readLink : Link → Nat
  | .child p => (s.info p).child
  | .sib i => (s.info i).sibling

def writeLink : Link → Nat → Cedar
  | .child p, v => s.setChild p v
  | .sib i, v => s.setSibling i v

/-- The `loop` of `push_sibling`: advance to the link before which `label` is inserted. -/
def seekLink (base : Int) (label : Nat) : Nat → Link → Link
  | 0, c => c
  | fuel + 1, c =>
    let c' := Link.sib (ixor base (s.readLink c)).toNat
    if s.ordered && s.readLink c' != 0 && s.readLink c' < label then seekLink base label fuel c'
    else c'

/-- `push_sibling(from, base, label, has_child)`. -/
def pushSibling (frm : Nat) (base : Int) (label : Nat) (hasChild : Bool) : Cedar :=
  let keepOrder := if s.ordered then decide (label > (s.info frm).child) else (s.info frm).child == 0
  let c := if hasChild && keepOrder then s.seekLink base label 257 (.child frm) else .child frm
  let sibling := s.readLink c
  let s := s.writeLink c label
  s.setSibling (ixor base label).toNat sibling

/-- The `loop` of `pop_sibling`. -/
def popSiblingLoop (base : Int) (label : Nat) : Nat → Link → Cedar
  | 0, _ => s
  | fuel + 1, c =>
    let nl := s.readLink c
    if nl == label then s.writeLink c (s.info (ixor base label).toNat).sibling
    else popSiblingLoop base label fuel (.sib (ixor base nl).toNat)

/-- `pop_sibling(from, base, label)`. -/
def popSibling (frm : Int) (base : Int) (label : Nat) : Cedar :=
  s.popSiblingLoop base label 257 (.child frm.toNat)

/-- The `loop` of `consult`. -/
def consultLoop (baseN baseP : Int) : Nat → Nat → Nat → Bool
  | 0, _, cP => cP != 0
  | fuel + 1, cN, cP =>
    let cN := (s.info (ixor baseN cN).toNat).sibling
    let cP := (s.info (ixor baseP cP).toNat).sibling
    if cN != 0 && cP != 0 then consultLoop baseN baseP fuel cN cP else cP != 0

/-- `consult`: `true` when the new node's sibling set should be relocated. -/
def consult (baseN baseP : Int) (cN cP : Nat) : Bool := s.consultLoop baseN baseP 257 cN cP

/-- Collect chain labels from `c` while they are nonzero and satisfy `pred`. -/
def collectWhile (base : Int) (pred : Nat → Bool) : Nat → Nat → List Nat × Nat
  | 0, c => ([], c)
  | fuel + 1, c =>
    if c != 0 && pred c then
      let r := collectWhile base pred fuel (s.info (ixor base c).toNat).sibling
      (c :: r.1, r.2)
    else ([], c)

/-- `set_child`: the labels of a sibling set, with `label` inserted when `not_terminal`. -/
def setChildren (base : Int) (c : Nat) (label : Nat) (notTerminal : Bool) : List Nat :=
  let (pre0, c) := if c == 0 then ([0], (s.info (ixor base 0).toNat).sibling) else ([], c)
  let (pre1, c) := if s.ordered then s.collectWhile base (· ≤ label) 257 c else ([], c)
  let mid := if notTerminal then [label] else []
  let post := (s.collectWhile base (fun _ => true) 257 c).1
  pre0 ++ pre1 ++ mid ++ post

end Siblings

/-! ## Relocation (`resolve`) -/

/-- The grandchild loop of `resolve`: re-parent the children of a moved node to `to`. -/
def moveGrandchildren (to : Int) : Nat → Cedar → Nat → Cedar
  | 0, s, _ => s
  | fuel + 1, s, c =>
    let i := (ixor (s.baseOf to.toNat) c).toNat
    let s := s.setCheck i to
    let c := (s.info i).sibling
    if c == 0 then s else moveGrandchildren to fuel s c

/-- The `for` loop of `resolve`, over the labels still to move. Returns the state and `from_n`. -/
def relocLoop (base frm base' toPN : Int) (flag : Bool) (labelN : Nat) :
    List Nat → Cedar → Nat → Cedar × Nat
  | [], s, fromN => (s, fromN)
  | c :: rest, s, fromN =>
    let (s, to) := s.popENode base c frm
    let to' := ixor base' c
    let s := s.setSibling to.toNat (rest.headD 0)
    if flag && to' == toPN then relocLoop base frm base' toPN flag labelN rest s fromN
    else
      let s := s.setBase to.toNat (s.node to'.toNat).base
      let cond :=
        if s.reduced then decide ((s.node to.toNat).base < 0) && c != 0
        else decide ((s.node to.toNat).base > 0) && c != 0
      let s :=
        if cond then
          let gc := (s.info to'.toNat).child
          let s := s.setChild to.toNat gc
          moveGrandchildren to 257 s gc
        else s
      let fromN := if !flag && to' == (fromN : Int) then to.toNat else fromN
      let s :=
        if !flag && to' == toPN then
          let s := s.pushSibling fromN (ixor toPN labelN) labelN true
          let s := s.setChild to'.toNat 0
          let s :=
            if s.reduced then s.setBase to'.toNat VALUE_LIMIT
            else s.setBase to'.toNat (if labelN != 0 then -1 else 0)
          s.setCheck to'.toNat fromN
        else s.pushENode to'
      relocLoop base frm base' toPN flag labelN rest s fromN

/-- `resolve(from_n, base_n, label_n)`: relocate one of two conflicting sibling sets and return the
slot now free for `label_n`. -/
def resolve (s : Cedar) (fromN : Nat) (baseN : Int) (labelN : Nat) : Cedar × Int :=
  let toPN := ixor baseN labelN
  let fromP := (s.node toPN.toNat).check
  let baseP := s.baseOf fromP.toNat
  let flag := s.consult baseN baseP (s.info fromN).child (s.info fromP.toNat).child
  let children :=
    if flag then s.setChildren baseN (s.info fromN).child labelN true
    else s.setChildren baseP (s.info fromP.toNat).child 255 false
  let (s, base) := if children.length == 1 then s.findPlace else s.findPlaces children
  let base := ixor base (children.headD 0)
  let frm : Int := if flag then fromN else fromP
  let base' := if flag then baseN else baseP
  let s := if flag && children.headD 0 == labelN then s.setChild frm.toNat labelN else s
  let s := if s.reduced then s.setBase frm.toNat (-base - 1) else s.setBase frm.toNat base
  let (s, _) := relocLoop base frm base' toPN flag labelN children s fromN
  (s, if flag then ixor base labelN else toPN)

/-! ## Insertion -/

/-- `follow(from, label)`: the child of `from` labelled `label`, created if necessary. -/
def follow (s : Cedar) (frm : Nat) (label : Nat) : Cedar × Int :=
  let base := s.baseOf frm
  if base < 0 || (s.node (ixor base label).toNat).check < 0 then
    let (s, to) := s.popENode base label frm
    (s.pushSibling frm (ixor to label) label (decide (base ≥ 0)), to)
  else
    let to := ixor base label
    if (s.node to.toNat).check != frm then s.resolve frm base label else (s, to)

/-- `value_at_node(index)`. -/
def valueAtNode (s : Cedar) (i : Nat) : Option Int :=
  let n := s.node i
  if s.reduced && MIN_VALUE ≤ n.base && n.base ≤ MAX_VALUE then some n.base
  else
    let base := s.baseOf i
    if base < 0 then none
    else
      let t := s.node base.toNat
      if t.check == (i : Int) && MIN_VALUE ≤ t.base && t.base ≤ MAX_VALUE then some t.base else none

/-- The `while` loop of `update_`. -/
def updateLoop : List Nat → Cedar → Nat → Cedar × Nat
  | [], s, frm => (s, frm)
  | c :: cs, s, frm =>
    let s :=
      if s.reduced then
        let v := (s.node frm).base
        if v ≥ 0 && v != VALUE_LIMIT then
          let (s, to) := s.follow frm 0
          s.setBase to.toNat v
        else s
      else s
    let (s, to) := s.follow frm c
    updateLoop cs s to.toNat

/-- `update_(key, value, 0, 0)`: insert or overwrite; returns whether the key is new. -/
def update_ (s : Cedar) (key : List Nat) (value : Int) : Cedar × Bool :=
  let (s, frm) := updateLoop key s 0
  let isNew := (s.valueAtNode frm).isNone
  let (s, to) :=
    if s.reduced then
      let (s, to) := if (s.node frm).base ≥ 0 then (s, (frm : Int)) else s.follow frm 0
      let s := if (s.node to.toNat).base == VALUE_LIMIT then s.setBase to.toNat 0 else s
      (s, to)
    else s.follow frm 0
  (s.setBase to.toNat value, isNew)

/-- `update_validated`. -/
def updateValidated (s : Cedar) (key : List Nat) (value : Int) : Cedar :=
  let (s, isNew) := s.update_ key value
  if isNew then { s with entries := s.entries + 1 } else s

/-- The errors of `CedarError` that the model can produce. -/
inductive CedarError
  | emptyKey
  | nulByte (position : Nat)
  | invalidValue (value : Int)
  | duplicateKey (index : Nat)
  | keysNotSorted (index : Nat)
deriving Repr, BEq, DecidableEq

/-- `validate_entry`. -/
def validateEntry (key : List Nat) (value : Int) : Except CedarError Unit :=
  if key.isEmpty then .error .emptyKey
  else if 0 ∈ key then .error (.nulByte (key.idxOf 0))
  else if MIN_VALUE ≤ value ∧ value ≤ MAX_VALUE then .ok ()
  else .error (.invalidValue value)

/-- `update_bytes(key, value)`. -/
def updateBytes (s : Cedar) (key : List Nat) (value : Int) : Except CedarError Cedar :=
  match validateEntry key value with
  | .error e => .error e
  | .ok () => .ok (s.updateValidated key value)

/-! ## Lookup and deletion -/

section Lookup
variable (s : Cedar)

/-- The `while` loop of `find`: `some (from, rest)` where the walk stopped, or `none` when an
edge is missing. -/
def findWalk : List Nat → Nat → Option (Nat × List Nat)
  | [], frm => some (frm, [])
  | c :: cs, frm =>
    if s.reduced && decide ((s.node frm).base ≥ 0) then some (frm, c :: cs)
    else
      let to := (ixor (s.baseOf frm) c).toNat
      if (s.node to).check != frm then none else findWalk cs to

/-- `find(key, &mut from)` from the root: the result and the final cursor. -/
def find (key : List Nat) : Option Int × Nat :=
  match s.findWalk key 0 with
  | none => (none, 0)
  | some (frm, rest) =>
    if s.reduced && decide ((s.node frm).base ≥ 0) then
      (if rest.isEmpty then some (s.node frm).base else none, frm)
    else
      let n := s.node (s.baseOf frm).toNat
      (if n.check != frm then some NO_VALUE else some n.base, frm)

/-- `exact_match_search_bytes(key)`. -/
def exactMatch (key : List Nat) : Option (Int × Nat) :=
  if key.isEmpty || key.contains 0 then none
  else
    match (s.find key).1 with
    | some v => if v == NO_VALUE then none else some (v, key.length)
    | none => none

/-- The loop of `erase__`: free the terminal and every ancestor left without children. -/
def eraseLoop : Nat → Cedar → Nat → Int → Cedar
  | 0, s, _, _ => s
  | fuel + 1, s, frm, e =>
    let base := s.baseOf frm
    let hasSibling := (s.info (ixor base (s.info frm).child).toNat).sibling != 0
    let s := if hasSibling then s.popSibling frm base (toU8 (ixor base e)) else s
    let s := s.pushENode e
    let frm' := (s.node frm).check.toNat
    if hasSibling then s else eraseLoop fuel s frm' frm

/-- `erase__(from)`. -/
def erase__ (frm : Nat) : Cedar :=
  if s.reduced then
    let e : Int := if (s.node frm).base ≥ 0 then frm else s.baseOf frm
    eraseLoop (s.size + 1) s (s.node e.toNat).check.toNat e
  else eraseLoop (s.size + 1) s frm (s.baseOf frm)

/-- `erase_bytes(key)`: the new state and whether an entry was removed. -/
def eraseBytes (key : List Nat) : Cedar × Bool :=
  if key.isEmpty || key.contains 0 then (s, false)
  else
    match s.find key with
    | (some v, frm) =>
      if v != NO_VALUE then
        let s' := s.erase__ frm
        ({ s' with entries := s'.entries - 1 }, true)
      else (s, false)
    | (none, _) => (s, false)

end Lookup

/-! ## Queries -/

section Queries
variable (s : Cedar)

/-- `PrefixIter`, collected: `(value, position of the last byte)` for every stored prefix. -/
def prefixLoop : Nat → Nat → List Nat → List (Int × Nat)
  | _, _, [] => []
  | frm, i, c :: cs =>
    if c == 0 then []
    else if s.reduced && decide ((s.node frm).base ≥ 0) then []
    else
      let to := (ixor (s.baseOf frm) c).toNat
      if (s.node to).check != frm then []
      else if s.reduced && decide ((s.node to).base ≥ 0) then
        ((s.node to).base, i) :: prefixLoop to (i + 1) cs
      else
        let t := s.node (s.baseOf to).toNat
        if t.check == to && t.base != NO_VALUE then (t.base, i) :: prefixLoop to (i + 1) cs
        else prefixLoop to (i + 1) cs

/-- `common_prefix_search_bytes(key)`. -/
def commonPrefixSearch (key : List Nat) : List (Int × Nat) := s.prefixLoop 0 0 key

/-- The descent of `begin`: follow first-child links to the leftmost leaf. -/
def beginLoop : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, frm, _, p => (frm, p)
  | fuel + 1, frm, c, p =>
    if c == 0 then (frm, p)
    else
      let frm := (ixor (s.baseOf frm) c).toNat
      beginLoop fuel frm (s.info frm).child (p + 1)

/-- `begin(from, p)`: `(value, leaf, depth)` of the leftmost entry below `from`. -/
def begin (frm p : Nat) : Option Int × Nat × Nat :=
  let c := (s.info frm).child
  let c := if frm == 0 then (s.info (ixor (s.baseOf 0) c).toNat).sibling else c
  if frm == 0 && c == 0 then (none, frm, p)
  else
    let (frm, p) := s.beginLoop (s.size + 1) frm c p
    let n := s.node frm
    if s.reduced && decide (n.base ≥ 0) then (some n.base, frm, p)
    else (some (s.node (s.baseOf frm).toNat).base, frm, p)

/-- The upward walk of `next`. -/
def nextUp (root : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, frm, c, p => (frm, c, p)
  | fuel + 1, frm, c, p =>
    if c == 0 && frm != root then
      nextUp root fuel (s.node frm).check.toNat (s.info frm).sibling (p - 1)
    else (frm, c, p)

/-- `next(from, p, root)`: the entry after the one at leaf `from`. -/
def next (frm p root : Nat) : Option Int × Nat × Nat :=
  let c :=
    if s.reduced then
      if (s.node frm).base < 0 then (s.info (s.baseOf frm).toNat).sibling else 0
    else (s.info (s.baseOf frm).toNat).sibling
  let (frm, c, p) := s.nextUp root (s.size + 1) frm c p
  if c != 0 then s.begin (ixor (s.baseOf frm) c).toNat (p + 1) else (none, frm, p)

/-- `PrefixPredictIter`, collected. -/
def predictLoop (root : Nat) : Nat → Option Int × Nat × Nat → List (Int × Nat)
  | 0, _ => []
  | _ + 1, (none, _, _) => []
  | fuel + 1, (some v, frm, p) => (v, p) :: predictLoop root fuel (s.next frm p root)

/-- `common_prefix_predict_bytes(key)`. -/
def commonPrefixPredict (key : List Nat) : List (Int × Nat) :=
  if key.contains 0 then []
  else
    match s.find key with
    | (none, _) => []
    | (some _, frm) => s.predictLoop frm (s.size + 1) (s.begin frm 0)

/-- The labels collected by `child_labels(index)`. -/
def childLabelsLoop (base : Int) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, l => if l == 0 then [] else l :: childLabelsLoop base fuel (s.info (ixor base l).toNat).sibling

/-- `child_labels(index)`: the nonterminal child labels in chain order. -/
def childLabels (i : Nat) : List Nat :=
  if s.reduced && decide ((s.node i).base ≥ 0) then []
  else
    let base := s.baseOf i
    if base < 0 then []
    else
      let l := (s.info i).child
      let l := if l == 0 then (s.info base.toNat).sibling else l
      s.childLabelsLoop base 257 l

/-- The `Entries` iterator, collected. The stack holds `(node, parent key length, label)`. -/
def entriesLoop : Nat → List (Nat × Nat × Nat) → List Nat → List (List Nat × Int)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, (index, plen, lab) :: stack, key =>
    let key := key.take plen
    let key := if index != 0 then key ++ [lab] else key
    let base := s.baseOf index
    let pushed := (s.childLabels index).map fun (l : Nat) => ((ixor base l).toNat, key.length, l)
    match s.valueAtNode index with
    | some v => (key, v) :: entriesLoop fuel (pushed ++ stack) key
    | none => entriesLoop fuel (pushed ++ stack) key

/-- `entries()`, collected. -/
def entryList : List (List Nat × Int) := s.entriesLoop (s.size + 1) [(0, 0, 0)] []

end Queries

/-! ## Direct sorted construction -/

section Sorted
variable (kv : Array (List Nat × Int))

/-- `key_values[i].0[d]`. -/
@[inline] def labelAt (i d : Nat) : Nat := (kv.getD i ([], 0)).1.getD d 0
/-- `key_values[i].0.len()`. -/
@[inline] def keyLen (i : Nat) : Nat := (kv.getD i ([], 0)).1.length

/-- Skip the keys in `[c, stop)` that continue with `label` at `depth`. -/
def skipRun (depth label stop : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c =>
    if c < stop && keyLen kv c > depth && labelAt kv c depth == label then skipRun depth label stop fuel (c + 1)
    else c

/-- The child ranges `(label, start, end)` of the keys in `[c, stop)` at `depth`. -/
def groups (depth stop : Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | fuel + 1, c =>
    if c < stop then
      let label := labelAt kv c depth
      let c' := skipRun kv depth label stop stop (c + 1)
      (label, c, c') :: groups depth stop fuel c'
    else []

end Sorted

/-- The labeled loop of `allocate_bulk_siblings`. -/
def bulkLoop (base frm : Int) : List Nat → Cedar → Cedar
  | [], s => s
  | l :: ls, s =>
    let (s, to) := s.popENode base l frm
    bulkLoop base frm ls (s.setSibling to.toNat (ls.headD 0))

/-- `allocate_bulk_siblings(from, labels)`. -/
def allocateBulkSiblings (s : Cedar) (frm : Nat) (labels : List Nat) : Cedar × Int :=
  let (s, base) :=
    if frm == 0 then (s, (0 : Int))
    else
      let (s, first) := if labels.length == 1 then s.findPlace else s.findPlaces labels
      (s, ixor first (labels.headD 0))
  let s := if s.reduced then s.setBase frm (-base - 1) else s.setBase frm base
  let s :=
    if frm == 0 then (s.setChild frm 0).setSibling base.toNat (labels.headD 0)
    else s.setChild frm (labels.headD 0)
  (bulkLoop base frm labels s, base)

/-- The `pending` loop of `build_sorted_validated`. -/
def sortedLoop (kv : Array (List Nat × Int)) : Nat → List (Nat × Nat × Nat × Nat) → Cedar → Cedar
  | 0, _, s => s
  | _ + 1, [], s => s
  | fuel + 1, (frm, start, stop, depth) :: pending, s =>
    let terminal := if keyLen kv start == depth then some (kv.getD start ([], 0)).2 else none
    match s.reduced, terminal, stop == start + 1 with
    | true, some v, true => sortedLoop kv fuel pending (s.setBase frm v)
    | _, _, _ =>
      let cursor := start + (if terminal.isSome then 1 else 0)
      let gs := groups kv depth stop (stop + 1) cursor
      let labels := (if terminal.isSome then [0] else []) ++ gs.map (·.1)
      let (s, base) := s.allocateBulkSiblings frm labels
      let s := match terminal with
        | some v => s.setBase base.toNat v
        | none => s
      let pushed := gs.map fun g => ((ixor base g.1).toNat, g.2.1, g.2.2, depth + 1)
      sortedLoop kv fuel (pushed.reverse ++ pending) s

/-- `validate_sorted_entries`. -/
def validateSorted (kv : Array (List Nat × Int)) : Except CedarError Unit :=
  go 0 kv.toList none
where
  go : Nat → List (List Nat × Int) → Option (List Nat) → Except CedarError Unit
    | _, [], _ => .ok ()
    | i, (k, v) :: rest, prev =>
      match validateEntry k v with
      | .error e => .error e
      | .ok () =>
        match prev with
        | some p =>
          if p == k then .error (.duplicateKey i)
          else if decide (p < k) then go (i + 1) rest (some k)
          else .error (.keysNotSorted i)
        | none => go (i + 1) rest (some k)

/-- `CedarBuilder::from_sorted_bytes`: validate, then construct directly. -/
def fromSorted (reduced ordered : Bool) (maxTrial : Int) (kv : Array (List Nat × Int)) :
    Except CedarError Cedar :=
  match validateSorted kv with
  | .error e => .error e
  | .ok () =>
    let s := empty reduced ordered maxTrial
    if kv.isEmpty then .ok s
    else
      let fuel := kv.foldl (fun acc e => acc + e.1.length + 1) 1
      let s := sortedLoop kv fuel [(0, 0, kv.size, 0)] s
      .ok { s with entries := kv.size }

end Cedar
end Cedarwood
