import RefineXVII
namespace ReconXVII
open ReconXVI
-- The low-water mark determines exactly which initial bytes survive continuously.
theorem live_byte (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) (r : Result)
    (h : run v es t x a = some r) (j : Nat) (hj : j < r.top) :
    r.data[j]? = if (j:Int) < x+(profile es).low then a[j]? else some v := by
  induction es generalizing t x a with
  | nil =>
    rw [run] at h
    split at h
    · cases h
      rw [if_pos (by simp only [profile,zero]; change j < x at hj;omega)]
    · contradiction
  | cons e es ih =>
    simp only [run] at h
    split at h
    · rename_i ht
      have hv := profile_valid es
      unfold Valid at hv
      rw [ih _ _ _ h,resize_read _ _ _ _ _ ht.1 (by omega)]
      simp only [profile,join,atom]
      (repeat' split) <;> first | rfl | omega
    · contradiction

theorem all_bytes (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) (r : Result)
    (h : run v es t x a = some r) (hc : Clean a x) (j : Nat) (hj : j < a.size) :
    r.data[j]? = if j < r.top then
        (if (j:Int) < x+(profile es).low then a[j]? else some v)
      else some 0 := by
  obtain ⟨sz,_,clean⟩ := clean_run v es t x a r h
  split
  · exact live_byte _ _ _ _ _ _ h j (by assumption)
  · exact clean hc j (by omega) (by omega)

-- Equal final occupancy does not imply preservation of all originally live data.
theorem replace_example :
    run 9 [⟨1,-1⟩,⟨1,1⟩] 2 2 #[4,5,0] = some ⟨0,2,#[4,9,0]⟩ := by decide

theorem zero_on_free :
    run 9 [⟨1,-2⟩] 1 3 #[4,5,6] = some ⟨0,1,#[4,0,0]⟩ := by decide
end ReconXVII
