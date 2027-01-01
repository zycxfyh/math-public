import OPL181M037
import OPL181RootAdapter

namespace OPL181

theorem certM_symbolic : terminalOK 11 = true :=
  terminalOK_of_prefix_safe 11 cert_M037_root

theorem weighted_prefix_M (r : List Vertex)
    (hn : ((11 : Vertex)::r).Nodup)
    (hc : ((11 : Vertex)::r).IsChain (fun a b => b∈neighbors a)) :
    routeCondition 11 (11::r) ∧ oneArmCondition 11 (11::r) :=
  prefix_safe_root 11 cert_M037_root r hn hc

#print axioms cert_M001_root
#print axioms cert_M002_root
#print axioms cert_M003_root
#print axioms cert_M004_root
#print axioms cert_M005_root
#print axioms cert_M006_root
#print axioms cert_M007_root
#print axioms cert_M008_root
#print axioms cert_M009_root
#print axioms cert_M010_root
#print axioms cert_M011_root
#print axioms cert_M012_root
#print axioms cert_M013_root
#print axioms cert_M014_root
#print axioms cert_M015_root
#print axioms cert_M016_root
#print axioms cert_M017_root
#print axioms cert_M018_root
#print axioms cert_M019_root
#print axioms cert_M020_root
#print axioms cert_M021_root
#print axioms cert_M022_root
#print axioms cert_M023_root
#print axioms cert_M024_root
#print axioms cert_M025_root
#print axioms cert_M026_root
#print axioms cert_M027_root
#print axioms cert_M028_root
#print axioms cert_M029_root
#print axioms cert_M030_root
#print axioms cert_M031_root
#print axioms cert_M032_root
#print axioms cert_M033_root
#print axioms cert_M034_root
#print axioms cert_M035_root
#print axioms cert_M036_root
#print axioms cert_M037_root
#print axioms certM_symbolic
#print axioms weighted_prefix_M

end OPL181
