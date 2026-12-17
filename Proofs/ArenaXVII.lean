import MachineXVI
namespace ReconXVII
open ReconXVI
abbrev Buffer := Array UInt8

-- Fill n consecutive slots, without changing array length.
def fill (a : Buffer) (i : Nat) (v : UInt8) : Nat → Buffer
  | 0 => a
  | n+1 => fill (a.setIfInBounds i v) (i+1) v n

@[simp] theorem fill_size (a : Buffer) (i n : Nat) (v : UInt8) :
    (fill a i v n).size = a.size := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih => rw [fill,ih,Array.size_setIfInBounds]

theorem fill_read (a : Buffer) (i n j : Nat) (v : UInt8) (h : i+n ≤ a.size) :
    (fill a i v n)[j]? = if i ≤ j ∧ j < i+n then some v else a[j]? := by
  induction n generalizing a i with
  | zero => simp [fill]; intros; omega
  | succ n ih =>
    rw [fill,ih _ _ (by rw [Array.size_setIfInBounds];omega),Array.getElem?_setIfInBounds]
    (repeat' split) <;> first | rfl | omega

-- Stack prefix [0,x) is live. Growth writes the tag. Shrink clears the removed suffix.
def resize (a : Buffer) (x y : Nat) (v : UInt8) : Buffer :=
  if x ≤ y then fill a x v (y-x) else fill a y 0 (x-y)

@[simp] theorem resize_size (a : Buffer) (x y : Nat) (v : UInt8) :
    (resize a x y v).size = a.size := by unfold resize; split <;> simp

theorem resize_read (a : Buffer) (x y j : Nat) (v : UInt8)
    (hx : x ≤ a.size) (hy : y ≤ a.size) :
    (resize a x y v)[j]? =
      if x ≤ j ∧ j < y then some v else if y ≤ j ∧ j < x then some 0 else a[j]? := by
  unfold resize
  split <;> rw [fill_read _ _ _ _ _ (by omega)] <;> (repeat' split) <;> first | rfl | omega

def Clean (a : Buffer) (x : Nat) := ∀ j, x ≤ j → j < a.size → a[j]? = some 0

theorem resize_clean (a : Buffer) (x y : Nat) (v : UInt8)
    (hx : x ≤ a.size) (hy : y ≤ a.size) (h : Clean a x) : Clean (resize a x y v) y := by
  intro j hj hj'
  rw [resize_size] at hj'
  rw [resize_read _ _ _ _ _ hx hy]
  (repeat' split) <;> first | rfl | omega | exact h j (by omega) hj'

structure Result where
  fuel : Nat
  top : Nat
  data : Buffer
  deriving Repr, DecidableEq

def project (r : Result) : Nat × Int := (r.fuel,r.top)

-- The next cursor is checked before any write, even on the last event.
def run (v : UInt8) : List Event → Nat → Nat → Buffer → Option Result
  | [], t, x, a => if x ≤ a.size then some ⟨t,x,a⟩ else none
  | e::es, t, x, a =>
    let y := (x:Int)+e.change
    if x ≤ a.size ∧ e.ticks ≤ t ∧ 0 ≤ y ∧ y ≤ a.size then
      run v es (t-e.ticks) y.toNat (resize a x y.toNat v)
    else none
end ReconXVII
