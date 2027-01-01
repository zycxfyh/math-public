import OPL181R032
import OPL181RootAdapter

namespace OPL181

theorem certR_symbolic : terminalOK 16 = true :=
  terminalOK_of_prefix_safe 16 cert_R032_root

theorem weighted_prefix_R (r : List Vertex)
    (hn : ((16 : Vertex)::r).Nodup)
    (hc : ((16 : Vertex)::r).IsChain (fun a b => b∈neighbors a)) :
    routeCondition 16 (16::r) ∧ oneArmCondition 16 (16::r) :=
  prefix_safe_root 16 cert_R032_root r hn hc

#print axioms cert_R001_root
#print axioms cert_R002_root
#print axioms cert_R003_root
#print axioms cert_R004_root
#print axioms cert_R005_root
#print axioms cert_R006_root
#print axioms cert_R007_root
#print axioms cert_R008_root
#print axioms cert_R009_root
#print axioms cert_R010_root
#print axioms cert_R011_root
#print axioms cert_R012_root
#print axioms cert_R013_root
#print axioms cert_R014_root
#print axioms cert_R015_root
#print axioms cert_R016_root
#print axioms cert_R017_root
#print axioms cert_R018_root
#print axioms cert_R019_root
#print axioms cert_R020_root
#print axioms cert_R021_root
#print axioms cert_R022_root
#print axioms cert_R023_root
#print axioms cert_R024_root
#print axioms cert_R025_root
#print axioms cert_R026_root
#print axioms cert_R027_root
#print axioms cert_R028_root
#print axioms cert_R029_root
#print axioms cert_R030_root
#print axioms cert_R031_root
#print axioms cert_R032_root
#print axioms certR_symbolic
#print axioms weighted_prefix_R

end OPL181
