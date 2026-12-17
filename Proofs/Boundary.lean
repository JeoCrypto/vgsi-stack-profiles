import ObserveXVII
namespace Boundary
open ReconXVI ReconXVII AuditXVII

def probe (s : Summary) (es : List Event) :=
  execute (s.high - s.low).toNat es s.time (-s.low)

theorem legal (es : List Event) :
    0 ≤ -(profile es).low ∧ -(profile es).low ≤ (profile es).high - (profile es).low := by
  have v := profile_valid es
  unfold Valid at v
  omega

theorem own_probe (es : List Event) :
    probe (profile es) es = some (0, (profile es).net - (profile es).low) := by
  unfold probe
  rw [remaining _ _ _ _ (by unfold Fits; omega)]
  simp only [Option.some.injEq,Prod.mk.injEq]
  omega

theorem probe_forces (xs ys : List Event)
    (h : probe (profile xs) xs = probe (profile xs) ys) :
    (profile ys).time = (profile xs).time ∧
    (profile ys).net = (profile xs).net ∧
    (profile xs).low ≤ (profile ys).low ∧ (profile ys).high ≤ (profile xs).high := by
  rw [own_probe] at h
  unfold probe at h
  have fit := (succeeds ys _ _ _).mp (by rw [← h]; rfl)
  rw [remaining _ _ _ _ fit] at h
  have eq := Prod.mk.inj (Option.some.inj h)
  have v := profile_valid xs
  unfold Valid at v
  unfold Fits at fit
  omega

theorem two_probes (xs ys : List Event) :
    profile xs = profile ys ↔
      probe (profile xs) xs = probe (profile xs) ys ∧
      probe (profile ys) ys = probe (profile ys) xs := by
  constructor
  · intro h
    unfold probe
    simp only [execute_profile,h, and_self]
  · rintro ⟨h,k⟩
    have a := probe_forces _ _ h
    have b := probe_forces _ _ k
    cases ex : profile xs
    cases ey : profile ys
    rw [ex,ey] at a b
    simp only [Summary.mk.injEq] at a b ⊢
    omega

-- One directional test can accept a proper subinterval.
theorem one_insufficient :
    let a : List Event := [⟨0,1⟩,⟨0,-1⟩]
    let b : List Event := []
    probe (profile a) a = probe (profile a) b ∧
    probe (profile b) b ≠ probe (profile b) a := by decide

theorem concrete_probe (v : UInt8) (xs ys : List Event) :
    let s := profile xs
    (run v ys s.time (-s.low).toNat (Array.replicate (s.high-s.low).toNat 0)).map project =
      probe s ys := by
  have hl := (legal xs).1
  simp only [probe,refinement,Array.size_replicate,Int.toNat_of_nonneg hl]

theorem same_projection (v : UInt8) (xs ys : List Event) :
    (∀ t x a, (run v xs t x a).map project = (run v ys t x a).map project) ↔
      profile xs = profile ys := by
  constructor
  · intro h
    apply (two_probes xs ys).mpr
    exact ⟨(concrete_probe v xs xs).symm.trans ((h _ _ _).trans (concrete_probe v xs ys)),
      (concrete_probe v ys ys).symm.trans ((h _ _ _).symm.trans (concrete_probe v ys xs))⟩
  · intro h t x a
    simp only [refinement,execute_profile,h]
end Boundary
