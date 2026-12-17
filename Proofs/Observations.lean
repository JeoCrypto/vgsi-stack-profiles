import Boundary
import RegionsXVII
import RequestsXVII
namespace Boundary
open ReconXVI ReconXVII AuditXVII

-- Equality includes the entire byte array, with no premise on the initial free suffix.
theorem full_iff (v : UInt8) (xs ys : List Event) :
    (∀ t x a, run v xs t x a = run v ys t x a) ↔ profile xs = profile ys := by
  constructor
  · intro h
    exact (same_projection v xs ys).mp (fun t x a => by rw [h])
  · intro eq t x a
    have pr := (same_projection v xs ys).mpr eq t x a
    cases ex : run v xs t x a <;> cases ey : run v ys t x a <;>
      rw [ex,ey] at pr <;> first | rfl | contradiction | skip
    rename_i r s
    have p := Prod.mk.inj (Option.some.inj pr : (r.fuel,(r.top:Int)) = (s.fuel,(s.top:Int)))
    have top : r.top = s.top := by omega
    have data : r.data = s.data := by
      apply Array.ext_getElem?
      intro i
      rw [four_regions _ _ _ _ _ _ ex i,four_regions _ _ _ _ _ _ ey i,top,eq]
    cases r
    cases s
    simp only [Option.some.injEq,Result.mk.injEq]
    exact ⟨p.1,top,data⟩

theorem contextual_iff (v : UInt8) (xs ys : List Event) :
    (∀ pre post t x a, run v (pre ++ xs ++ post) t x a =
      run v (pre ++ ys ++ post) t x a) ↔ profile xs = profile ys := by
  constructor
  · intro h
    apply (full_iff v xs ys).mp
    simpa using h [] []
  · intro eq pre post
    apply (full_iff _ _ _).mpr
    simp only [append,eq]

theorem counted_iff (v : UInt8) (xs ys : List Event) :
    (∀ t x a, countedRun v xs t x a = countedRun v ys t x a) ↔
      profile xs = profile ys ∧ requests xs = requests ys := by
  constructor
  · intro h
    have eq : ∀ t x a, run v xs t x a = run v ys t x a := by
      intro t x a
      have hh := congrArg (Option.map Prod.fst) (h t x a)
      rw [counted_run_eq,counted_run_eq] at hh
      cases ex : run v xs t x a <;> cases ey : run v ys t x a <;> rw [ex,ey] at hh <;> exact hh
    refine ⟨(full_iff _ _ _).mp eq,?_⟩
    let s := profile xs
    let a : Buffer := Array.replicate (s.high-s.low).toNat 0
    have witness := (concrete_probe v xs xs).trans (own_probe xs)
    have hh := h s.time (-s.low).toNat a
    rw [counted_run_eq,counted_run_eq,← eq] at hh
    change (run v xs s.time (-s.low).toNat a).map project = _ at witness
    cases he : run v xs s.time (-s.low).toNat a with
    | none => rw [he] at witness; contradiction
    | some r => rw [he] at hh; exact (Prod.mk.inj (Option.some.inj hh)).2
  · rintro ⟨eq,rq⟩ t x a
    rw [counted_run_eq,counted_run_eq,(full_iff v xs ys).mpr eq,rq]

theorem requests_append (xs ys : List Event) :
    requests (xs ++ ys) = requests xs + requests ys := by
  induction xs with
  | nil => simp [requests]
  | cons e es ih => simp only [List.cons_append,requests,ih,Nat.add_assoc]

-- No fixed finite fuel range suffices for arbitrary traces.
theorem no_fixed_range (k : Nat) :
    ∃ xs ys, profile xs ≠ profile ys ∧
      ∀ (v : UInt8) t x a, t ≤ k → run v xs t x a = run v ys t x a := by
  refine ⟨[⟨k+1,0⟩],[⟨k+2,0⟩],?_,?_⟩
  · intro h
    have := congrArg Summary.time h
    simp [profile,atom,join,zero] at this
  · intro v t x a h
    simp [run,show ¬k+1 ≤ t by omega,show ¬k+2 ≤ t by omega]
end Boundary
