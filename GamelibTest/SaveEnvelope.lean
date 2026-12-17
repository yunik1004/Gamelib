import Gamelib.Verification.Save.Envelope

namespace GamelibTest.SaveEnvelope
open Gamelib

private def raw : SaveCodec Nat Nat :=
  ⟨id,fun n => if n < 10 then some n else none⟩

private def parity (data : Nat) := data % 2
private def save := raw.enveloped "v2" parity
private def original := save.encode 3

private def failure (r : SaveCodec.Envelope String Nat Nat) :=
  match raw.readEnvelope "v2" parity r with
  | .ok _ => none
  | .error e => some e

#guard failure original == none
#guard failure ⟨"v1",11,0⟩ == some (.version "v2" "v1")
#guard failure ⟨"v2",11,0⟩ == some (.checksum 1 0)
#guard failure ⟨"v2",11,1⟩ == some .unreadable

#guard original == ⟨"v2",3,1⟩
#guard save.decode original == some 3
#guard save.decode {original with version := "v1"} == none
#guard save.decode {original with checksum := 0} == none
#guard save.decode {original with payload := 4} == none
#guard save.decode {original with payload := 5} == some 5
#guard save.decode (save.encode 10) == none
#guard save.checkRestore SaveCodec.checkExact 10 == some (.unreadable ⟨"v2",10,0⟩)

private def lossy : SaveCodec Nat Nat := ⟨parity,some⟩
#guard (lossy.enveloped 1 parity).checkRestore SaveCodec.checkExact 3 ==
  some (.rejected ⟨1,1,1⟩ 1 ())

-- The stored payload can contain functions and needs no equality test.
example (codec : SaveCodec Nat (Nat → Nat)) (s : Nat) (digest : (Nat → Nat) → Bool) :
    (codec.enveloped 2 digest).decode ((codec.enveloped 2 digest).encode s) =
      codec.decode (codec.encode s) := by simp

example {S D A E I : Type} (codec : SaveCodec S D) (game : Gamelib.System S A E)
    (allowed : S → Bool) (check : S → S → Option I) (digest : D → Nat)
    (ok : codec.Restores game allowed check) :
    (codec.enveloped "v2" digest).Restores game allowed check := by simpa using ok

-- The payload schema and the outer format version can change independently.
private structure Data where
  schema : Nat
  rooms : Nat

private def inner : SaveCodec Nat Data :=
  ⟨fun n => ⟨1,n⟩, fun d => if d.schema == 1 && d.rooms ≤ 12 then some d.rooms else none⟩

private def tag (d : Data) := (d.schema * 7 + d.rooms) % 11

private def inspect (version schema n checksum : Nat) :=
  match inner.readEnvelope 1 tag ⟨version,⟨schema,n⟩,checksum⟩ with
  | .ok s => Sum.inr s
  | .error issue => Sum.inl issue

private def oracle (v s n h : Nat) : Sum (SaveCodec.EnvelopeIssue Nat Nat) Nat :=
  if v != 1 then .inl (.version 1 v)
  else if h != (7*s+n)%11 then .inl (.checksum ((7*s+n)%11) h)
  else if s != 1 || n > 12 then .inl .unreadable
  else .inr n

#guard (List.range 4).all fun v => (List.range 4).all fun s =>
  (List.range 33).all fun n => (List.range 14).all fun h =>
    inspect v s n h == oracle v s n h

end GamelibTest.SaveEnvelope
