import ArenaXVII
namespace Driver
open ReconXVI ReconXVII

-- Input is emitted by compare.py. Never reconstruct initial data from a cursor.
private def events : List Int → List Event
  | t::d::rest => ⟨t.toNat,d⟩ :: events rest
  | _ => []

def render : Option Result → String
  | none => "X"
  | some r =>
    let bytes := String.intercalate "," (r.data.toList.map toString)
    s!"{r.fuel}:{r.top}:{bytes}"

abbrev Process := UInt8 → List Event → Nat → Nat → Buffer → IO String

private def oneLine (process : Process) (line : String) : IO Unit := do
  let ns := (line.trimAscii.toString.splitOn " ").map String.toInt!
  match ns with
  | v::t::x::n::rest =>
    let data := (rest.take n.toNat).map (fun i => i.toNat.toUInt8)
    let tail := rest.drop n.toNat
    unless v ≥ 0 && v ≤ 255 && t ≥ 0 && x ≥ 0 && n ≥ 0 &&
           n.toNat == data.length && tail.length % 2 == 0 do
      throw (IO.userError "Malformed generated header or event list")
    IO.println (← process v.toNat.toUInt8 (events tail) t.toNat x.toNat data.toArray)
  | _ => throw (IO.userError "Expected generated case")

def drive (process : Process) : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    oneLine process line
end Driver
