import BytesXVII
open ReconXVI ReconXVII
def alphabet : List Event := [⟨1,-2⟩,⟨0,-1⟩,⟨3,0⟩,⟨0,1⟩,⟨1,2⟩]
def words : Nat → List (List Event)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun e => (words n).map (e :: ·)
def configs : List (Nat × Nat × Nat × UInt8) :=
  [(255,255,0,9),(256,256,0,9),(257,257,0,9),(510,510,0,9),(511,511,0,9),(512,512,0,9),(1024,1024,0,9),(0,0,0,0),(1,0,3,255),(3,2,4,9),(4,2,6,127),(6,3,20,0),(9,4,20,201),(2,3,8,7)]
def main : IO Unit := do
  for n in [:1] do
    for es in words n do
      for (cap,x,t,v) in configs do
        let a := ((List.range cap).map fun i => if i < x then (i+1).toUInt8 else 0).toArray
        match run v es t x a with
        | none => IO.println "X"
        | some r =>
          let bytes := String.intercalate "," (r.data.toList.map toString)
          IO.println s!"{r.fuel}:{r.top}:{bytes}"
