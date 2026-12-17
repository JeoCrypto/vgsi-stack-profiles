import ProfileXVI
namespace ReconXVI
-- Direct interpreter. The initial state and every event boundary are checked.
def execute (cap : Nat) : List Event → Nat → Int → Option (Nat × Int)
  | [], t, x => if 0 ≤ x ∧ x ≤ cap then some (t,x) else none
  | e::es, t, x =>
    if 0 ≤ x ∧ x ≤ cap ∧ e.ticks ≤ t then execute cap es (t-e.ticks) (x+e.change)
    else none

def Fits (s : Summary) (cap t : Nat) (x : Int) : Prop :=
  s.time ≤ t ∧ 0 ≤ x+s.low ∧ x+s.high ≤ cap

theorem cons_fits (e : Event) (es : List Event) (cap t : Nat) (x : Int) :
    Fits (profile (e::es)) cap t x ↔
    (0 ≤ x ∧ x ≤ cap ∧ e.ticks ≤ t) ∧ Fits (profile es) cap (t-e.ticks) (x+e.change) := by
  have h := profile_valid es
  unfold Valid at h
  simp only [Fits,profile,join,atom]
  omega

theorem succeeds (es : List Event) (cap t : Nat) (x : Int) :
    (execute cap es t x).isSome = true ↔ Fits (profile es) cap t x := by
  induction es generalizing t x with
  | nil => simp [execute,profile,zero,Fits]
  | cons e es ih =>
    rw [cons_fits,execute]
    split <;> rename_i h <;> simp only [h,ih,true_and,false_and] <;> decide

theorem remaining (es : List Event) (cap t : Nat) (x : Int)
    (h : Fits (profile es) cap t x) :
    execute cap es t x = some (t-(profile es).time,x+(profile es).net) := by
  induction es generalizing t x with
  | nil => simp [Fits,profile,zero] at h; simp [execute,profile,zero,h]
  | cons e es ih =>
    rw [cons_fits] at h
    rw [execute,if_pos h.1,ih _ _ h.2]
    simp only [profile,join,atom,Option.some.injEq,Prod.mk.injEq]
    omega

theorem split_fits (a b : Summary) (cap t : Nat) (x : Int) :
    Fits (join a b) cap t x ↔
    Fits a cap t x ∧ Fits b cap (t-a.time) (x+a.net) := by
  simp only [Fits,join]
  omega

theorem tight (es : List Event) (x : Int) (h : 0 ≤ x+(profile es).low) :
    let s := profile es
    (execute (x+s.high).toNat es s.time x).isSome = true ∧
    ∀ cap t, (execute cap es t x).isSome = true →
      (x+s.high).toNat ≤ cap ∧ s.time ≤ t := by
  simp only [succeeds,Fits]
  constructor
  · omega
  · intro cap t hh; omega

theorem impossible (es : List Event) (x : Int) (h : x+(profile es).low < 0)
    (cap t : Nat) : execute cap es t x = none := by
  cases eq : execute cap es t x with
  | none => rfl
  | some v =>
    have hf := (succeeds es cap t x).mp (by rw [eq];rfl)
    unfold Fits at hf
    omega
end ReconXVI
