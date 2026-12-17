import Exact
import Residue
import RefinementOrder
import ObserveXVII
import RegionsXVII
import RequestsXVII
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean
set_option maxHeartbeats 100000000 in
run_elab do
  let mods := [`ProfileXVI, `MachineXVI, `LoopsXVI, `LimitsXVI, `ArenaXVII, `RefineXVII, `BytesXVII, `RegionsXVII, `RequestsXVII, `ObserveXVII, `Boundary, `Observations, `RefinementOrder, `Residue, `Sentinel, `Exact]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut seen := 0
  let mut count := 0
  let mut thms := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless mods.contains m.module do continue
    let mut localThms := 0
    for d in data.constants do
      if let .axiomInfo _ := d then throwError "Local axiom {d.name}"
      if let .thmInfo _ := d then localThms := localThms+1
      for ax in ← collectAxioms d.name do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {d.name}"
    seen := seen + 1
    count := count + data.constants.size
    thms := thms + localThms
    logInfo m!"{m.module} {data.constants.size} constants {localThms} theorem entries"
  unless seen == mods.length do throwError "Missing modules"
  logInfo m!"PASS {seen} modules {count} constants {thms} theorem entries"
#print axioms AuditXVII.free_byte
#print axioms AuditXVII.four_regions
#print axioms AuditXVII.clean_iff_peak
#print axioms AuditXVII.resize_self
#print axioms AuditXVII.stationary
#print axioms AuditXVII.dirty_suffix
#print axioms AuditXVII.repaired_suffix
#print axioms AuditXVII.two_tags
#print axioms AuditXVII.fill_count
#print axioms AuditXVII.resize_count
#print axioms AuditXVII.counted_run_eq
#print axioms AuditXVII.count_success
#print axioms AuditXVII.equal_profile_unequal_requests
#print axioms AuditXVII.execute_profile
#print axioms AuditXVII.three_paths
#print axioms Boundary.legal
#print axioms Boundary.own_probe
#print axioms Boundary.probe_forces
#print axioms Boundary.two_probes
#print axioms Boundary.one_insufficient
#print axioms Boundary.concrete_probe
#print axioms Boundary.same_projection
#print axioms Boundary.full_iff
#print axioms Boundary.contextual_iff
#print axioms Boundary.counted_iff
#print axioms Boundary.requests_append
#print axioms Boundary.no_fixed_range
#print axioms Boundary.single_probe
#print axioms Boundary.count_probe_forces
#print axioms Boundary.two_counted
#print axioms Boundary.same_status
#print axioms Boundary.byte_dependency
#print axioms Boundary.residue_iff
#print axioms Boundary.secret_erased
#print axioms Boundary.secret_survives
#print axioms Boundary.tight_success
#print axioms Boundary.marked_iff
#print axioms Boundary.sentinel
#print axioms Boundary.realise_profile
#print axioms Boundary.collision
#print axioms Boundary.exact_markers
