import ArenaXVII
namespace AuditXVII
open ReconXVI ReconXVII

-- Count one logical setIfInBounds request per recursive fill step,
-- including writes whose value happens to be unchanged.
def countedFill (a : Buffer) (i : Nat) (v : UInt8) : Nat → Buffer × Nat
  | 0 => (a,0)
  | n+1 =>
    let q := countedFill (a.setIfInBounds i v) (i+1) v n
    (q.1,q.2+1)

theorem fill_count (a : Buffer) (i : Nat) (v : UInt8) (n : Nat) :
    countedFill a i v n = (fill a i v n,n) := by
  induction n generalizing a i with
  | zero => rfl
  | succ n ih => simp only [countedFill,ih,fill]

def countedResize (a : Buffer) (x y : Nat) (v : UInt8) : Buffer × Nat :=
  if x ≤ y then countedFill a x v (y-x) else countedFill a y 0 (x-y)

theorem resize_count (a : Buffer) (x y : Nat) (v : UInt8) :
    countedResize a x y v = (resize a x y v, ((y:Int)-x).natAbs) := by
  unfold countedResize resize
  split <;> rw [fill_count] <;> congr 1 <;> omega

def requests : List Event → Nat
  | [] => 0
  | e::es => e.change.natAbs + requests es

-- A failure hides the partial result and the counter, just as run hides the buffer.
def countedRun (v : UInt8) : List Event → Nat → Nat → Buffer → Option (Result × Nat)
  | [], t, x, a => if x ≤ a.size then some (⟨t,x,a⟩,0) else none
  | e::es, t, x, a =>
    let y := (x:Int)+e.change
    if x ≤ a.size ∧ e.ticks ≤ t ∧ 0 ≤ y ∧ y ≤ a.size then
      let q := countedResize a x y.toNat v
      (countedRun v es (t-e.ticks) y.toNat q.1).map (fun r => (r.1,q.2+r.2))
    else none

theorem counted_run_eq (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) :
    countedRun v es t x a = (run v es t x a).map (fun r => (r,requests es)) := by
  induction es generalizing t x a with
  | nil => simp only [countedRun,run,requests]; split <;> rfl
  | cons e es ih =>
    simp only [countedRun,run]
    split
    · rename_i h
      rw [resize_count, ih]
      have he : (((x:Int) + e.change).toNat:Int) - x = e.change := by omega
      simp only [Option.map_map,Function.comp_def,requests,he]
    · rfl

theorem count_success (v : UInt8) (es : List Event) (t x : Nat) (a : Buffer) (r : Result)
    (h : run v es t x a = some r) :
    countedRun v es t x a = some (r, requests es) := by
  rw [counted_run_eq,h]
  rfl

-- Identical declared time, extrema, net change, length, tag and initial array.
-- Different numbers of logical writes, despite identical final results.
theorem equal_profile_unequal_requests :
    let a : List Event := [⟨0,1⟩,⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩]
    let b : List Event := [⟨0,1⟩,⟨0,-1⟩,⟨0,1⟩,⟨0,-1⟩]
    profile a = profile b ∧ a.length = b.length ∧
    countedRun 7 a 0 0 #[0] = some (⟨0,0,#[0]⟩,2) ∧
    countedRun 7 b 0 0 #[0] = some (⟨0,0,#[0]⟩,4) := by decide
end AuditXVII
