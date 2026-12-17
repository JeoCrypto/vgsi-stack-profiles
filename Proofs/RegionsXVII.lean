import BytesXVII
namespace AuditXVII
open ReconXVI ReconXVII

-- An arbitrary free suffix need not be zero. Exactly the part below the peak is wiped.
theorem free_byte (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) (r : Result)
    (h : run v es t x a = some r) (j : Nat) (hj : r.top ≤ j) :
    r.data[j]? = if (j:Int) < x + (profile es).high then some 0 else a[j]? := by
  induction es generalizing t x a with
  | nil =>
    rw [run] at h
    split at h
    · cases h
      rw [if_neg (by simp only [profile,zero]; change x ≤ j at hj; omega)]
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

-- All indices, including out-of-bounds, with no initial cleanliness premise.
theorem four_regions (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) (r : Result)
    (h : run v es t x a = some r) (j : Nat) :
    r.data[j]? = if j < r.top then
        (if (j:Int) < x + (profile es).low then a[j]? else some v)
      else (if (j:Int) < x + (profile es).high then some 0 else a[j]?) := by
  split
  · exact live_byte _ _ _ _ _ _ h j (by assumption)
  · exact free_byte _ _ _ _ _ _ h j (by omega)

-- Exact criterion for a clean final free suffix for the given successful trace.
theorem clean_iff_peak (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) (r : Result)
    (h : run v es t x a = some r) :
    Clean r.data r.top ↔ Clean a ((x:Int) + (profile es).high).toNat := by
  have sz := (clean_run v es t x a r h).1
  have ht := (final_state v es t x a r h).2
  have hv := profile_valid es
  unfold Valid at hv
  constructor
  · intro hc j hj hj'
    have htop : r.top ≤ j := by omega
    have hz := hc j htop (by omega)
    rw [free_byte _ _ _ _ _ _ h j htop, if_neg (by omega)] at hz
    exact hz
  · intro hc j hj hj'
    rw [free_byte _ _ _ _ _ _ h j hj]
    split
    · rfl
    · exact hc j (by omega) (by omega)

theorem resize_self (a : Buffer) (x : Nat) (v : UInt8) : resize a x x v = a := by
  simp [resize,fill]

theorem stationary (a : Buffer) (x t k : Nat) (v : UInt8) (hx : x ≤ a.size) (hk : k ≤ t) :
    run v [⟨k,0⟩] t x a = some ⟨t-k,x,a⟩ := by
  simp [run,hx,hk,resize_self]

-- One released cell is wiped, while the untouched byte at the peak survives.
theorem dirty_suffix :
    run 9 [⟨1,1⟩,⟨1,-1⟩] 2 1 #[4,5,6] = some ⟨0,1,#[4,0,6]⟩ := by decide

theorem repaired_suffix :
    run 9 [⟨1,1⟩,⟨1,-1⟩] 2 1 #[4,5,0] = some ⟨0,1,#[4,0,0]⟩ := by decide

-- Two separate calls can use different tags.
theorem two_tags :
    ((run 9 [⟨0,1⟩] 0 0 #[0,0]).bind fun q => run 7 [⟨0,1⟩] q.fuel q.top q.data) =
      some ⟨0,2,#[9,7]⟩ := by decide
end AuditXVII
