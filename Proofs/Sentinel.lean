import RefinementOrder
namespace Boundary
open ReconXVI ReconXVII AuditXVII

def capacity (s : Summary) := (s.high - s.low).toNat
def start (s : Summary) := (-s.low).toNat
def edges (c : Nat) (r : Result) := (project r, r.data[0]?, r.data[c-1]?)
def inspect (v : UInt8) (s : Summary) (a : Buffer) (ys : List Event) :=
  (run v ys s.time (start s) a).map (edges a.size)

-- Only endpoints that can be missed by a smaller excursion need a marker.
def Marked (v : UInt8) (s : Summary) (a : Buffer) : Prop :=
  (s.low < 0 ∧ s.low < s.net → a[0]? ≠ some v) ∧
  (0 < s.high ∧ s.net < s.high → a[a.size-1]? ≠ some 0)

theorem tight_success (v : UInt8) (xs : List Event) (a : Buffer)
    (sz : a.size = capacity (profile xs)) :
    ∃ r, run v xs (profile xs).time (start (profile xs)) a = some r := by
  have hv := profile_valid xs
  unfold Valid at hv
  have ok := (succeeds_iff v xs (profile xs).time (start (profile xs)) a).mpr
    (by unfold Fits start; rw [sz]; unfold capacity; omega)
  cases h : run v xs (profile xs).time (start (profile xs)) a with
  | none => rw [h] at ok; contradiction
  | some r => exact ⟨r,rfl⟩

theorem marked_iff (v : UInt8) (xs ys : List Event) (a : Buffer)
    (sz : a.size = capacity (profile xs)) (mark : Marked v (profile xs) a) :
    inspect v (profile xs) a xs = inspect v (profile xs) a ys ↔
      profile xs = profile ys := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := tight_success v xs a sz
    unfold inspect at h
    rw [hr] at h
    cases hs : run v ys (profile xs).time (start (profile xs)) a with
    | none => rw [hs] at h; contradiction
    | some s =>
      rw [hs] at h
      obtain ⟨p,l,u⟩ := (show project r = project s ∧ r.data[0]? = s.data[0]? ∧
          r.data[a.size-1]? = s.data[a.size-1]? by
        simpa only [Option.map_some,Option.some.injEq,edges,Prod.mk.injEq] using h)
      have pr := (show probe (profile xs) xs = probe (profile xs) ys by
        have hp : (run v xs (profile xs).time (start (profile xs)) a).map project =
            (run v ys (profile xs).time (start (profile xs)) a).map project := by rw [hr,hs]; exact congrArg some p
        rw [refinement,refinement,sz] at hp
        unfold start at hp
        rw [Int.toNat_of_nonneg (legal xs).1] at hp
        exact hp)
      obtain ⟨t,d,lo,hi⟩ := probe_forces _ _ pr
      have rv := (final_state _ _ _ _ _ _ hr).2
      have sv := (final_state _ _ _ _ _ _ hs).2
      have vx := profile_valid xs
      have vy := profile_valid ys
      unfold Valid at vx vy
      unfold capacity at sz
      unfold start at rv sv
      have low : (profile xs).low = (profile ys).low := by
        apply Classical.byContradiction; intro hn
        rw [live_byte _ _ _ _ _ _ hr 0 (by omega), live_byte _ _ _ _ _ _ hs 0 (by omega)] at l
        unfold start at l
        rw [if_neg (by omega), if_pos (by omega)] at l
        exact mark.1 (by constructor <;> omega) l.symm
      have high : (profile xs).high = (profile ys).high := by
        apply Classical.byContradiction; intro hn
        rw [free_byte _ _ _ _ _ _ hr _ (by omega), free_byte _ _ _ _ _ _ hs _ (by omega)] at u
        unfold start at u
        rw [if_pos (by omega), if_neg (by omega)] at u
        exact mark.2 (by constructor <;> omega) u.symm
      cases a1 : profile xs
      cases a2 : profile ys
      rw [a1,a2] at low high
      rw [a1,a2] at t d
      simp only [Summary.mk.injEq]
      exact ⟨t.symm,d.symm,low,high⟩
  · intro h
    unfold inspect
    rw [(full_iff v xs ys).mpr h]

def marker (v : UInt8) : UInt8 := if v = 1 then 2 else 1

theorem sentinel (v : UInt8) (xs ys : List Event) :
    let a := Array.replicate (capacity (profile xs)) (marker v)
    inspect v (profile xs) a xs = inspect v (profile xs) a ys ↔
      ∀ t x b, run v xs t x b = run v ys t x b := by
  intro a
  rw [full_iff]
  apply marked_iff _ _ _ _ (by simp [a])
  have ne : marker v ≠ v ∧ marker v ≠ 0 := by
    unfold marker
    split
    · subst v; decide
    · constructor <;> first | decide | exact Ne.symm (by assumption)
  unfold Marked
  simp only [a,Array.getElem?_replicate]
  constructor <;> intro _ <;> split <;> simp [ne.1,ne.2]
end Boundary
