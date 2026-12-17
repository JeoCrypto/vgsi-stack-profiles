import Observations
namespace Boundary
open ReconXVI ReconXVII AuditXVII

-- The closed-open interval of cells crossed by the cursor is [m,M).
def Outside (es : List Event) (x j : Nat) : Prop :=
  (j:Int) < x + (profile es).low ∨ x + (profile es).high ≤ (j:Int)

theorem same_status (v : UInt8) (es : List Event) (t x : Nat) (a b : Buffer)
    (sz : a.size = b.size) :
    (run v es t x a).map project = (run v es t x b).map project := by
  rw [refinement,refinement,sz]

theorem byte_dependency (v : UInt8) (es : List Event) (t x : Nat)
    (a b : Buffer) (r s : Result)
    (ha : run v es t x a = some r) (hb : run v es t x b = some s)
    (j : Nat) :
    r.data[j]? = s.data[j]? ↔ (Outside es x j → a[j]? = b[j]?) := by
  have hr := (final_state _ _ _ _ _ _ ha).2
  have hs := (final_state _ _ _ _ _ _ hb).2
  have top : r.top = s.top := by omega
  have hp := profile_valid es
  unfold Valid at hp
  rw [four_regions _ _ _ _ _ _ ha j,four_regions _ _ _ _ _ _ hb j,top]
  by_cases h : Outside es x j
  · rw [show (Outside es x j → a[j]? = b[j]?) ↔ a[j]? = b[j]? from
      ⟨fun f => f h, fun e _ => e⟩]
    unfold Outside at h
    (repeat' split) <;> first | rfl | omega
  · have eq : ¬ ((j:Int) < x + (profile es).low ∨ x + (profile es).high ≤ (j:Int)) := h
    rw [if_neg (by omega : ¬ (j:Int) < x + (profile es).low),
        if_pos (by omega : (j:Int) < x + (profile es).high)]
    simp [h,show ¬(j:Int) < x + (profile es).low by omega,show (j:Int) < x + (profile es).high by omega]

theorem residue_iff (v : UInt8) (es : List Event) (t x : Nat)
    (a b : Buffer) (r s : Result)
    (ha : run v es t x a = some r) (hb : run v es t x b = some s) :
    r = s ↔ ∀ j, Outside es x j → a[j]? = b[j]? := by
  constructor
  · intro h j
    apply (byte_dependency _ _ _ _ _ _ _ _ ha hb j).mp
    rw [h]
  · intro agree
    have hr := final_state _ _ _ _ _ _ ha
    have hs := final_state _ _ _ _ _ _ hb
    have data : r.data = s.data := Array.ext_getElem? fun j =>
      (byte_dependency _ _ _ _ _ _ _ _ ha hb j).mpr (agree j)
    have fuel : r.fuel = s.fuel := hr.1.trans hs.1.symm
    have top : r.top = s.top := Int.ofNat_inj.mp (hr.2.trans hs.2.symm)
    cases r
    cases s
    simp only [Result.mk.injEq]
    exact ⟨fuel,top,data⟩

theorem secret_erased :
    run 9 [⟨1,2⟩,⟨1,-2⟩] 2 1 #[4,5,6,7] =
    run 9 [⟨1,2⟩,⟨1,-2⟩] 2 1 #[4,41,42,7] := by decide

theorem secret_survives :
    run 9 [⟨1,2⟩,⟨1,-2⟩] 2 1 #[4,5,6,7] ≠
    run 9 [⟨1,2⟩,⟨1,-2⟩] 2 1 #[4,5,6,8] := by decide
end Boundary
