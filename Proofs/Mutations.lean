import Residue
open ReconXVI ReconXVII
def alphabet : List Event := [⟨1,-2⟩,⟨0,-1⟩,⟨3,0⟩,⟨0,1⟩,⟨1,2⟩]
def words : Nat → List (List Event)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun e => (words n).map (e :: ·)
def main : IO Unit := do
  for n in [:4] do
    for es in words n do
      for c in [1:7] do
        let a := Array.replicate c (42 : UInt8)
        for x in [:c+1] do
          for j in [:c] do
            let b := a.setIfInBounds j 99
            match run 7 es 9 x a, run 7 es 9 x b with
            | none,none => IO.println "X"
            | some u,some w => IO.println (if u == w then "E" else "D")
            | _,_ => throw (IO.userError "Input-dependent status")
