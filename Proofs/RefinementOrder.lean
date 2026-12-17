import Observations
namespace Boundary
open ReconXVI ReconXVII AuditXVII

-- Preserve every successful observation of the first program.
def Preserves (xs ys : List Event) : Prop :=
  ∀ c t x z, execute c xs t x = some z → execute c ys t x = some z

theorem single_probe (xs ys : List Event) :
    Preserves xs ys ↔ probe (profile xs) xs = probe (profile xs) ys := by
  constructor
  · intro h
    have hh := h _ _ _ _ (own_probe xs)
    exact (own_probe xs).trans hh.symm
  · intro h c t x z ok
    obtain ⟨ht,hd,hl,hu⟩ := probe_forces _ _ h
    have fa := (succeeds xs c t x).mp (by rw [ok];rfl)
    have fb : Fits (profile ys) c t x := by unfold Fits at *; omega
    rw [remaining _ _ _ _ fa] at ok
    rw [remaining _ _ _ _ fb,ht,hd]
    exact ok

def countProbe (v : UInt8) (s : Summary) (es : List Event) :=
  countedRun v es s.time (-s.low).toNat (Array.replicate (s.high-s.low).toNat 0)

theorem count_probe_forces (v : UInt8) (xs ys : List Event)
    (h : countProbe v (profile xs) xs = countProbe v (profile xs) ys) :
    probe (profile xs) xs = probe (profile xs) ys ∧ requests xs = requests ys := by
  let s := profile xs
  let a : Buffer := Array.replicate (s.high-s.low).toNat 0
  have hx := (concrete_probe v xs xs).trans (own_probe xs)
  change (run v xs s.time (-s.low).toNat a).map project = _ at hx
  unfold countProbe at h
  rw [counted_run_eq,counted_run_eq] at h
  rw [← concrete_probe v xs xs,← concrete_probe v xs ys]
  generalize he : run v xs s.time (-s.low).toNat a = rx at hx h ⊢
  generalize hf : run v ys s.time (-s.low).toNat a = ry at h ⊢
  cases rx with
  | none => contradiction
  | some r =>
    cases ry with
    | none => contradiction
    | some q =>
      have e := Prod.mk.inj (Option.some.inj h)
      exact ⟨by rw [e.1],e.2⟩

theorem two_counted (v : UInt8) (xs ys : List Event) :
    (∀ t x a, countedRun v xs t x a = countedRun v ys t x a) ↔
      countProbe v (profile xs) xs = countProbe v (profile xs) ys ∧
      countProbe v (profile ys) ys = countProbe v (profile ys) xs := by
  constructor
  · intro h
    exact ⟨h _ _ _,(h _ _ _).symm⟩
  · rintro ⟨h,k⟩
    obtain ⟨p,r⟩ := count_probe_forces _ _ _ h
    exact (counted_iff _ _ _).mpr ⟨(two_probes _ _).mpr ⟨p,(count_probe_forces _ _ _ k).1⟩,r⟩
end Boundary
