import Observations
open ReconXVI ReconXVII AuditXVII Boundary

def alphabet : List Event := [⟨1,-2⟩,⟨0,-1⟩,⟨3,0⟩,⟨0,1⟩,⟨1,2⟩]
def words : Nat → List (List Event)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun e => (words n).map (e :: ·)
def agrees (s : Summary) (xs ys : List Event) : Bool × Bool × Bool :=
  let a := Array.replicate (s.high-s.low).toNat (0 : UInt8)
  let x := (-s.low).toNat
  let r := run 7 xs s.time x a
  let q := run 7 ys s.time x a
  (r.map project == q.map project, r == q,
    countedRun 7 xs s.time x a == countedRun 7 ys s.time x a)
def main : IO Unit := do
  let cases := (List.range 4).flatMap words
  for xs in cases do
    for ys in cases do
      let p := profile xs
      let q := profile ys
      let (a,b,c) := agrees p xs ys
      let (d,e,f) := agrees q xs ys
      unless (a && d) == (p == q) && (b && e) == (p == q) &&
        (c && f) == (p == q && requests xs == requests ys) do
        throw (IO.userError "inconsistent pair")
      IO.println s!"{a.toNat}{b.toNat}{c.toNat}{d.toNat}{e.toNat}{f.toNat}"
