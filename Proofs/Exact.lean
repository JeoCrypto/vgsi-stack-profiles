import Sentinel
namespace Boundary
open ReconXVI ReconXVII AuditXVII

-- Realize any valid profile, including a zero-width one, by three moves.
def realise (s : Summary) : List Event :=
  [⟨s.time,s.low⟩, ⟨0,s.high-s.low⟩, ⟨0,s.net-s.high⟩]

theorem realise_profile (s : Summary) (h : Valid s) : profile (realise s) = s := by
  cases s
  simp only [Valid] at h
  simp only [realise,profile,join,atom,zero,Summary.mk.injEq]
  omega

-- Removing one excursion by just one cell can hide behind its final value.
theorem collision (v : UInt8) (xs : List Event) (a : Buffer) (q : Summary)
    (sz : a.size = capacity (profile xs)) (valid : Valid q)
    (ht : q.time = (profile xs).time) (hd : q.net = (profile xs).net)
    (hl : q.low = (profile xs).low ∨
      (q.low = (profile xs).low + 1 ∧ a[0]? = some v))
    (hu : q.high = (profile xs).high ∨
      (q.high = (profile xs).high - 1 ∧ a[a.size-1]? = some 0)) :
    run v xs (profile xs).time (start (profile xs)) a =
      run v (realise q) (profile xs).time (start (profile xs)) a := by
  have pq := realise_profile q valid
  obtain ⟨r, hr⟩ := tight_success v xs a sz
  have vx := profile_valid xs
  unfold Valid at vx
  unfold capacity at sz
  have ok := (succeeds_iff v (realise q) (profile xs).time (start (profile xs)) a).mpr
    (by rw [pq]; unfold Fits start; omega)
  cases hs : run v (realise q) (profile xs).time (start (profile xs)) a with
  | none => rw [hs] at ok; contradiction
  | some s =>
    rw [hr]
    obtain ⟨rf,rt⟩ := final_state _ _ _ _ _ _ hr
    obtain ⟨sf,st⟩ := final_state _ _ _ _ _ _ hs
    rw [pq,ht] at sf
    rw [pq,hd] at st
    have top : r.top = s.top := by omega
    have bytes : r.data = s.data := by
      apply Array.ext_getElem?
      intro i
      rw [four_regions _ _ _ _ _ _ hr i,four_regions _ _ _ _ _ _ hs i,pq,top]
      unfold start
      split
      · rcases hl with eq | ⟨eq,h⟩
        · rw [eq]
        by_cases index : i = 0
        · subst i; simp only [h,ite_self]
        · rw [if_neg (by omega),if_neg (by omega)]
      · rcases hu with eq | ⟨eq,h⟩
        · rw [eq]
        by_cases index : i = a.size-1
        · subst i; simp only [h,ite_self]
        · by_cases inside : i < a.size
          · rw [if_pos (by omega),if_pos (by omega)]
          · rw [if_neg (by omega),if_neg (by omega)]
    cases r
    cases s
    simp only [Option.some.injEq,Result.mk.injEq]
    exact ⟨rf.trans sf.symm,top,bytes⟩

-- Characterize a complete single input for this fixed trace and tight resources.
theorem exact_markers (v : UInt8) (xs : List Event) (a : Buffer)
    (sz : a.size = capacity (profile xs)) :
    (∀ ys, inspect v (profile xs) a xs = inspect v (profile xs) a ys →
      profile xs = profile ys) ↔ Marked v (profile xs) a := by
  constructor
  · intro test
    have vp := profile_valid xs
    unfold Valid at vp
    constructor
    · intro lo bad
      let q := { profile xs with low := (profile xs).low + 1 }
      have hq : Valid q := by simp only [Valid,q]; omega
      have hh := collision v xs a q sz hq rfl rfl (.inr ⟨rfl,bad⟩) (.inl rfl)
      have eq := test (realise q) (by unfold inspect; rw [hh])
      rw [realise_profile q hq] at eq
      have he := congrArg Summary.low eq
      change (profile xs).low = (profile xs).low + 1 at he
      omega
    · intro hi bad
      let q := { profile xs with high := (profile xs).high - 1 }
      have hq : Valid q := by simp only [Valid,q]; omega
      have hh := collision v xs a q sz hq rfl rfl (.inl rfl) (.inr ⟨rfl,bad⟩)
      have eq := test (realise q) (by unfold inspect; rw [hh])
      rw [realise_profile q hq] at eq
      have he := congrArg Summary.high eq
      change (profile xs).high = (profile xs).high - 1 at he
      omega
  · intro guard ys
    exact (marked_iff _ _ _ _ sz guard).mp
end Boundary
