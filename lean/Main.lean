/-
# `cedar-model`: replay an operation trace through the Lean model

```
cedar-model <tracefile>
```

The first line is `cedar <reduced 0|1> <ordered 0|1> <max_trial>`. Every following line is one
operation; keys are lowercase hex byte strings, `-` is the empty key:

```
sorted <n>          direct construction from the next n lines `<key> <value>` (first operation only)
u <key> <value>     update_bytes
e <key>             erase_bytes
x <key>             exact_match_search_bytes
p <key>             common_prefix_search_bytes
r <key>             common_prefix_predict_bytes
n                   entries
```

Output, one line per operation:

```
sorted, u   ok <len> <digest>       |  err <error>
e           <removed 0|1> <len> <digest>
x           <value>:<length>        |  -
p, r        <value>:<n>,...         |  -
n           <key>:<value>,...       |  -
```

`digest` is the 64-bit FNV-1a hash of the state's v1 serialization (`Cedar.serialize`), so the
complete allocator and trie state is compared after every mutation. The last line is
`final <hex serialization>`. The operations are the definitions of `Cedarwood/Model.lean`, the same
ones the theorems are about.
-/
import Cedarwood.Model
import Cedarwood.Serialize

open Cedarwood

def tokens (line : String) : List String :=
  (line.splitOn " ").filter fun t => !t.isEmpty

def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
  else .error s!"invalid hex digit '{c}'"

def parseKey (t : String) : Except String (List Nat) := do
  if t == "-" then return []
  let cs := t.toList
  if cs.length % 2 != 0 then throw s!"odd-length hex key '{t}'"
  let rec go : List Char → Except String (List Nat)
    | a :: b :: rest => do
      let hi ← hexDigit a
      let lo ← hexDigit b
      return (hi * 16 + lo) :: (← go rest)
    | _ => return []
  go cs

def parseInt (t : String) : Except String Int :=
  match t.toInt? with
  | some v => .ok v
  | none => .error s!"not an integer: '{t}'"

def parseNat (t : String) : Except String Nat :=
  match t.toNat? with
  | some v => .ok v
  | none => .error s!"not a natural number: '{t}'"

def hexByte (n : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d.getD (n / 16 % 16) '0', d.getD (n % 16) '0']

def showKey (k : List Nat) : String :=
  if k.isEmpty then "-" else String.join (k.map hexByte)

def showPairs (l : List (Int × Nat)) : String :=
  if l.isEmpty then "-" else ",".intercalate (l.map fun (v, n) => s!"{v}:{n}")

def showEntries (l : List (List Nat × Int)) : String :=
  if l.isEmpty then "-" else ",".intercalate (l.map fun (k, v) => s!"{showKey k}:{v}")

def showError : Cedar.CedarError → String
  | .emptyKey => "empty"
  | .nulByte p => s!"nul:{p}"
  | .invalidValue v => s!"value:{v}"
  | .duplicateKey i => s!"duplicate:{i}"
  | .keysNotSorted i => s!"unsorted:{i}"

def status (s : Cedar) : String := s!"{s.entries} {s.digest.toNat}"

/-- Run one operation line. Lines after `sorted <n>` are consumed by that operation. -/
def step (s : Cedar) (op : List String) (rest : List String) :
    Except String (Cedar × String × List String) := do
  match op with
  | ["sorted", n] =>
    let n ← parseNat n
    let mut kv : Array (List Nat × Int) := #[]
    for line in rest.take n do
      match tokens line with
      | [k, v] => kv := kv.push (← parseKey k, ← parseInt v)
      | _ => throw s!"bad sorted entry '{line}'"
    match Cedar.fromSorted s.reduced s.ordered s.maxTrial kv with
    | .ok s' => return (s', s!"ok {status s'}", rest.drop n)
    | .error e => return (s, s!"err {showError e}", rest.drop n)
  | ["u", k, v] =>
    match s.updateBytes (← parseKey k) (← parseInt v) with
    | .ok s' => return (s', s!"ok {status s'}", rest)
    | .error e => return (s, s!"err {showError e}", rest)
  | ["e", k] =>
    let (s', removed) := s.eraseBytes (← parseKey k)
    return (s', s!"{if removed then 1 else 0} {status s'}", rest)
  | ["x", k] =>
    let r := match s.exactMatch (← parseKey k) with
      | some (v, n) => s!"{v}:{n}"
      | none => "-"
    return (s, r, rest)
  | ["p", k] => return (s, showPairs (s.commonPrefixSearch (← parseKey k)), rest)
  | ["r", k] => return (s, showPairs (s.commonPrefixPredict (← parseKey k)), rest)
  | ["n"] => return (s, showEntries s.entryList, rest)
  | _ => throw s!"unknown operation '{" ".intercalate op}'"

partial def run (s : Cedar) (lines : List String) (out : IO.FS.Stream) : IO Cedar := do
  match lines with
  | [] => return s
  | line :: rest =>
    let op := tokens line
    if op.isEmpty then run s rest out
    else
      match step s op rest with
      | .ok (s', r, rest') =>
        out.putStrLn r
        run s' rest' out
      | .error e => throw (IO.userError e)

def parseHeader (line : String) : Except String Cedar := do
  match tokens line with
  | ["cedar", reduced, ordered, maxTrial] =>
    let reduced ← parseNat reduced
    let ordered ← parseNat ordered
    let maxTrial ← parseInt maxTrial
    if maxTrial ≤ 0 then throw "max_trial must be positive"
    return Cedar.empty (reduced == 1) (ordered == 1) maxTrial
  | _ => throw "header must be: cedar <reduced 0|1> <ordered 0|1> <max_trial>"

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let text ← IO.FS.readFile path
    match text.splitOn "\n" with
    | header :: lines =>
      match parseHeader header with
      | .ok s =>
        let out ← IO.getStdout
        let s ← run s lines out
        out.putStrLn s!"final {String.join (s.serialize.toList.map fun b => hexByte b.toNat)}"
        return 0
      | .error e =>
        IO.eprintln e
        return 2
    | [] =>
      IO.eprintln "empty trace"
      return 2
  | _ =>
    IO.eprintln "usage: cedar-model <tracefile>"
    return 2
