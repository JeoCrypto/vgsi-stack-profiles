import LoopsXVI
namespace ReconXVI
-- If the initial stock can be chosen, the smallest capacity is the span.
theorem capacity_iff (es : List Event) (cap t : Nat) :
    (∃ x, (execute cap es t x).isSome = true) ↔
      (profile es).time ≤ t ∧ (profile es).high - (profile es).low ≤ (cap:Int) := by
  simp only [succeeds,Fits]
  constructor
  · rintro ⟨x,h⟩; omega
  · intro h; exact ⟨-(profile es).low,by omega⟩

-- A common capacity and initial stock for all repetitions. Time scales separately.
theorem uniform_memory (es : List Event) :
    (∃ cap x, ∀ n : Nat,
      (execute cap (copies es (n+1)) ((n+1)*(profile es).time) x).isSome = true) ↔
      (profile es).net = 0 := by
  constructor
  · rintro ⟨cap,x,h⟩
    have H := (capacity_iff (copies es (cap+1+1)) cap _).mp ⟨x,h (cap+1)⟩
    have b := H.2
    rw [repeated_high,repeated_low] at b
    have v := profile_valid es
    unfold Valid at v
    by_cases hz : (profile es).net = 0
    · exact hz
    · have hpos : (1:Int) ≤ max 0 (profile es).net - min 0 (profile es).net := by omega
      have hh := Int.mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg (cap+1))
      rw [Int.mul_one,Int.mul_sub] at hh
      omega
  · intro h
    refine ⟨((profile es).high - (profile es).low).toNat,-(profile es).low,?_⟩
    intro n
    rw [safe_reuse es h]
    omega

-- Adding a constant duration per event changes no occupancy.
def charge (p : Nat) (e : Event) : Event := ⟨e.ticks+p,e.change⟩

theorem overhead (p : Nat) (es : List Event) :
    profile (es.map (charge p)) =
      {profile es with time := (profile es).time + es.length*p} := by
  induction es with
  | nil => simp [profile,zero]
  | cons e es ih =>
    simp only [List.map_cons,profile,ih,join,atom,charge,List.length_cons,Nat.succ_mul,
      Summary.mk.injEq]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

-- Two blocks have equal isolated peaks. Their order changes the required capacity.
def keep : List Event := [⟨1,8⟩,⟨1,-5⟩]
def temp : List Event := [⟨1,8⟩,⟨1,-8⟩]
theorem order_matters :
    (profile keep).high = 8 ∧ (profile temp).high = 8 ∧
    (profile (keep ++ temp)).high = 11 ∧
    execute 8 (keep ++ temp) 4 0 = none ∧
    execute 8 (temp ++ keep) 4 0 = some (0,3) := by decide

theorem transient_underflow :
    (profile [⟨1,-1⟩,⟨1,1⟩]).net = 0 ∧
    execute 10 [⟨1,-1⟩,⟨1,1⟩] 2 0 = none := by decide
end ReconXVI
