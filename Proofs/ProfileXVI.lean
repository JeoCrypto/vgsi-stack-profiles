import Std
namespace ReconXVI
structure Event where
  ticks : Nat
  change : Int
  deriving Repr, DecidableEq

structure Summary where
  time : Nat
  net : Int
  low : Int
  high : Int
  deriving Repr, DecidableEq

def zero : Summary := ⟨0,0,0,0⟩
def atom (e : Event) : Summary := ⟨e.ticks,e.change,min 0 e.change,max 0 e.change⟩
def join (a b : Summary) : Summary :=
  ⟨a.time+b.time,a.net+b.net,min a.low (a.net+b.low),max a.high (a.net+b.high)⟩

def profile : List Event → Summary
  | [] => zero
  | e::es => join (atom e) (profile es)

def Valid (s : Summary) : Prop :=
  s.low ≤ 0 ∧ s.low ≤ s.net ∧ 0 ≤ s.high ∧ s.net ≤ s.high

theorem join_assoc (a b c : Summary) : join (join a b) c = join a (join b c) := by
  simp only [join,Summary.mk.injEq]
  omega

theorem valid_join {a b : Summary} (ha : Valid a) (hb : Valid b) : Valid (join a b) := by
  unfold Valid at *
  simp only [join]
  omega

theorem profile_valid (es : List Event) : Valid (profile es) := by
  induction es with
  | nil => unfold Valid; decide
  | cons e es ih =>
    apply valid_join _ ih
    simp only [Valid,atom]
    omega

theorem zero_left {s : Summary} (h : Valid s) : join zero s = s := by
  cases s
  simp only [Valid,zero,join,Summary.mk.injEq] at *
  omega

theorem zero_right {s : Summary} (h : Valid s) : join s zero = s := by
  cases s
  simp only [Valid,zero,join,Summary.mk.injEq] at *
  omega

theorem append (xs ys : List Event) :
    profile (xs ++ ys) = join (profile xs) (profile ys) := by
  induction xs with
  | nil => exact (zero_left (profile_valid ys)).symm
  | cons e xs ih => simp only [List.cons_append,profile,ih,join_assoc]

-- One pass, left-to-right, constant number of registers.
def stream (es : List Event) (init : Summary := zero) :=
  es.foldl (fun s e => join s (atom e)) init

theorem stream_aux (es : List Event) (s : Summary) (h : Valid s) :
    stream es s = join s (profile es) := by
  induction es generalizing s with
  | nil => exact (zero_right h).symm
  | cons e es ih =>
    change stream es (join s (atom e)) = _
    rw [ih _ (valid_join h (by simp only [Valid,atom]; omega)),join_assoc]
    rfl

theorem stream_correct (es : List Event) : stream es = profile es := by
  rw [stream_aux es zero (by unfold Valid;decide),zero_left (profile_valid es)]
end ReconXVI
