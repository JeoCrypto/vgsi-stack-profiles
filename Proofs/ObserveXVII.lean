import RefineXVII
namespace AuditXVII
open ReconXVI ReconXVII

-- Reconstruct the abstract outcome from the four fields alone, without run or execute.
def decode (s : Summary) (cap t : Nat) (x : Int) : Option (Nat × Int) :=
  if s.time ≤ t ∧ 0 ≤ x + s.low ∧ x + s.high ≤ cap then
    some (t - s.time, x + s.net)
  else none

-- This comparison covers all integer initial cursors of the abstract machine.
theorem execute_profile (es : List Event) (cap t : Nat) (x : Int) :
    execute cap es t x = decode (profile es) cap t x := by
  unfold decode
  split
  · rename_i h
    exact remaining es cap t x h
  · rename_i h
    cases he : execute cap es t x with
    | none => rfl
    | some q =>
      exact False.elim (h ((succeeds es cap t x).mp (by rw [he]; rfl)))

-- The same observation for every concrete array, including failures.
theorem three_paths (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) :
    (run v es t x a).map project = execute a.size es t x ∧
    execute a.size es t x = decode (profile es) a.size t x :=
  ⟨refinement v es t x a, execute_profile es a.size t x⟩

end AuditXVII
