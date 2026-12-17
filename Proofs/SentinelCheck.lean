import Exact
open ReconXVI ReconXVII Boundary

def alphabet : List Event := [⟨1,-2⟩,⟨0,-1⟩,⟨3,0⟩,⟨0,1⟩,⟨1,2⟩]
def words : Nat → List (List Event)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun e => (words n).map (e :: ·)
def main : IO Unit := do
  let cases := (List.range 4).flatMap words
  for xs in cases do
    for ys in cases do
      let p := profile xs
      for v in ([0,1,7,255] : List UInt8) do
        let a := Array.replicate (capacity p) (marker v)
        let z := Array.replicate (capacity p) (0 : UInt8)
        let r := inspect v p a xs
        let s := inspect v p a ys
        let both := r == s
        let left := r.map (fun q => (q.1,q.2.1)) == s.map (fun q => (q.1,q.2.1))
        let right := r.map (fun q => (q.1,q.2.2)) == s.map (fun q => (q.1,q.2.2))
        let zeros := inspect v p z xs == inspect v p z ys
        unless both == (p == profile ys) do
          throw (IO.userError "inconsistent sentinel result")
        IO.println s!"{both.toNat}{left.toNat}{right.toNat}{zeros.toNat}"
