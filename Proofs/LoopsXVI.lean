import MachineXVI
namespace ReconXVI
def copies (xs : List Event) : Nat → List Event
  | 0 => []
  | n+1 => xs ++ copies xs n

theorem repeated_time (xs : List Event) (n : Nat) :
    (profile (copies xs n)).time = n*(profile xs).time := by
  induction n with
  | zero => simp [copies,profile,zero]
  | succ n ih => simp only [copies,append,join,ih,Nat.succ_mul];omega

theorem repeated_net (xs : List Event) (n : Nat) :
    (profile (copies xs n)).net = (n:Int)*(profile xs).net := by
  induction n with
  | zero => simp [copies,profile,zero]
  | succ n ih =>
    simp only [copies,append,join,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem repeated_high (xs : List Event) (n : Nat) :
    (profile (copies xs (n+1))).high =
      (profile xs).high + (n:Int)*max 0 (profile xs).net := by
  induction n with
  | zero =>
    simp only [copies,List.append_nil,Int.natCast_zero,Int.zero_mul,Int.add_zero]
  | succ n ih =>
    rw [copies,append]
    simp only [join,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
    by_cases h : 0 ≤ (profile xs).net
    · have h' := Int.mul_nonneg (Int.natCast_nonneg n) h
      rw [show max 0 (profile xs).net = (profile xs).net by omega]
      omega
    · rw [show max 0 (profile xs).net = 0 by omega,Int.mul_zero]
      omega

theorem repeated_low (xs : List Event) (n : Nat) :
    (profile (copies xs (n+1))).low =
      (profile xs).low + (n:Int)*min 0 (profile xs).net := by
  induction n with
  | zero =>
    simp only [copies,List.append_nil,Int.natCast_zero,Int.zero_mul,Int.add_zero]
  | succ n ih =>
    rw [copies,append]
    simp only [join,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
    by_cases h : (profile xs).net ≤ 0
    · have h' := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) h
      rw [show min 0 (profile xs).net = (profile xs).net by omega]
      omega
    · rw [show min 0 (profile xs).net = 0 by omega,Int.mul_zero]
      omega

theorem reusable_iff (xs : List Event) :
    ((profile (copies xs 2)).high = (profile xs).high ∧
     (profile (copies xs 2)).low = (profile xs).low) ↔ (profile xs).net = 0 := by
  rw [repeated_high xs 1,repeated_low xs 1]
  simp only [Int.natCast_one,Int.one_mul]
  omega

theorem safe_reuse (xs : List Event) (h : (profile xs).net = 0)
    (n cap t : Nat) (x : Int) :
    (execute cap (copies xs (n+1)) t x).isSome = true ↔
      (n+1)*(profile xs).time ≤ t ∧ 0 ≤ x+(profile xs).low ∧ x+(profile xs).high ≤ cap := by
  simp only [succeeds,Fits,repeated_time,repeated_high,repeated_low,h,show max (0:Int) 0 = 0 by rfl,show min (0:Int) 0 = 0 by rfl,
    Int.mul_zero,Int.add_zero]
end ReconXVI
