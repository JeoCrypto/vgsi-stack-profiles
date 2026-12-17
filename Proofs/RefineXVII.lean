import ArenaXVII
import LimitsXVI
namespace ReconXVII
open ReconXVI
theorem invalid (es : List Event) (cap t : Nat) (x : Int) (h : x < 0 ∨ cap < x) :
    execute cap es t x = none := by
  cases es <;> rw [execute,if_neg (by omega)]

theorem refinement (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) :
    (run v es t x a).map project = execute a.size es t x := by
  induction es generalizing t x a with
  | nil => simp [run,execute,project]
  | cons e es ih =>
    simp only [run,execute]
    split
    · rename_i h
      rw [ih,resize_size,if_pos (by omega),Int.toNat_of_nonneg (by omega)]
    · rename_i h
      split
      · rw [invalid _ _ _ _ (by omega)]; rfl
      · rfl

theorem succeeds_iff (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) :
    (run v es t x a).isSome = true ↔ Fits (profile es) a.size t x := by
  rw [← succeeds,← refinement v,Option.isSome_map]

theorem final_state (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) (r : Result)
    (h : run v es t x a = some r) :
    r.fuel = t-(profile es).time ∧ (r.top:Int) = x+(profile es).net := by
  have hf := (succeeds_iff v es t x a).mp (by rw [h];rfl)
  have he := refinement v es t x a
  rw [h,remaining _ _ _ _ hf] at he
  exact Prod.mk.inj (Option.some.inj he)

theorem clean_run (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) (r : Result)
    (h : run v es t x a = some r) :
    r.data.size = a.size ∧ r.top ≤ a.size ∧ (Clean a x → Clean r.data r.top) := by
  induction es generalizing t x a with
  | nil =>
    rw [run] at h
    split at h
    · cases h; exact ⟨rfl,by assumption,fun z => z⟩
    · contradiction
  | cons e es ih =>
    simp only [run] at h
    split at h
    · rename_i ht
      obtain ⟨sz,le,hc⟩ := ih _ _ _ h
      rw [resize_size] at sz le
      exact ⟨sz,le,fun ha => hc (resize_clean _ _ _ _ ht.1 (by omega) ha)⟩
    · contradiction

theorem uniform (v : UInt8) (es : List Event) :
    (∃ (a : Buffer) (x : Nat), ∀ n : Nat,
      (run v (copies es (n+1)) ((n+1)*(profile es).time) x a).isSome = true) ↔
      (profile es).net = 0 := by
  rw [← uniform_memory]
  constructor
  · rintro ⟨a,x,h⟩
    exact ⟨a.size,x,fun n => (succeeds _ _ _ _).mpr ((succeeds_iff _ _ _ _ _).mp (h n))⟩
  · rintro ⟨cap,x,h⟩
    have hx : 0 ≤ x := by
      apply Int.le_of_not_gt; intro hn
      have hh := h 0
      rw [invalid _ _ _ _ (by omega)] at hh
      contradiction
    refine ⟨Array.replicate cap 0,x.toNat,?_⟩
    intro n
    rw [succeeds_iff,Array.size_replicate,Int.toNat_of_nonneg hx]
    exact (succeeds _ _ _ _).mp (h n)
end ReconXVII
