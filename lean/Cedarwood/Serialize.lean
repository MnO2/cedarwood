/-
# The v1 binary format

`Cedar.serialize` writes exactly the bytes of `Cedar::save_to_writer` (see `docs/serialization.md`):
the 88-byte header followed by every node, node-info, block and reject entry, little-endian.
The differential test digests these bytes after every operation, so the complete allocator and
trie state of the model is compared with the Rust implementation, not just query results.
-/
import Cedarwood.Model

namespace Cedarwood
namespace Cedar

/-- Append the `n ≤ 8` low-order little-endian bytes of the two's-complement integer `x`. -/
def putLE (out : ByteArray) (n : Nat) (x : Int) : ByteArray := Id.run do
  let mut out := out
  let mut u : UInt64 := x.toInt64.toUInt64
  for _ in [0:n] do
    out := out.push u.toUInt8
    u := u >>> 8
  return out

/-- `save_to_writer`. -/
def serialize (s : Cedar) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for b in "CEDARW".toUTF8 do
    out := out.push b
  out := out.push 0 |>.push 0
  out := putLE out 2 1 -- major
  out := putLE out 2 0 -- minor
  out := out.push 1 -- little endian
  out := out.push (if s.reduced then 1 else 0)
  out := putLE out 2 (if s.ordered then 1 else 0)
  out := putLE out 4 s.maxTrial
  out := putLE out 4 s.headFull
  out := putLE out 4 s.headClosed
  out := putLE out 4 s.headOpen
  for v in [s.array.size, s.ninfos.size, s.blocks.size, s.reject.size, s.capacity, s.size,
      s.entries] do
    out := putLE out 8 v
  for n in s.array do
    out := putLE out 4 n.base
    out := putLE out 4 n.check
  for i in s.ninfos do
    out := out.push (UInt8.ofNat i.sibling) |>.push (UInt8.ofNat i.child)
  for b in s.blocks do
    out := putLE out 4 b.prev
    out := putLE out 4 b.next
    out := putLE out 2 b.num
    out := putLE out 2 b.reject
    out := putLE out 4 b.trial
    out := putLE out 4 b.eHead
  for r in s.reject do
    out := putLE out 2 r
  return out

/-- 64-bit FNV-1a. -/
def fnv1a (bytes : ByteArray) : UInt64 :=
  bytes.foldl (fun acc b => (acc ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The state digest printed after every mutation. -/
def digest (s : Cedar) : UInt64 := fnv1a s.serialize

end Cedar
end Cedarwood
