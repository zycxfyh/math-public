import OPL181K025
import OPL181RootAdapter

namespace OPL181

theorem certK_symbolic : terminalOK 9 = true :=
  terminalOK_of_prefix_safe 9 cert_K025_root

theorem weighted_prefix_K (r : List Vertex)
    (hn : ((9 : Vertex)::r).Nodup)
    (hc : ((9 : Vertex)::r).IsChain (fun a b => b∈neighbors a)) :
    routeCondition 9 (9::r) ∧ oneArmCondition 9 (9::r) :=
  prefix_safe_root 9 cert_K025_root r hn hc

#print axioms cert_K001_root
#print axioms cert_K002_root
#print axioms cert_K004_root
#print axioms cert_K005_root
#print axioms cert_K006_root
#print axioms cert_K007_root
#print axioms cert_K008_root
#print axioms cert_K009_root
#print axioms cert_K010_root
#print axioms cert_K011_root
#print axioms cert_K012_root
#print axioms cert_K013_root
#print axioms cert_K014_root
#print axioms cert_K015_root
#print axioms cert_K016_root
#print axioms cert_K017_root
#print axioms cert_K018_root
#print axioms cert_K019_root
#print axioms cert_K020_root
#print axioms cert_K021_root
#print axioms cert_K022_root
#print axioms cert_K023_root
#print axioms cert_K024_root
#print axioms cert_K025_root
#print axioms terminalOK_of_prefix_safe
#print axioms prefix_safe_of_terminalOK
#print axioms prefix_safe_iff_terminalOK
#print axioms terminal_prefix_safe_from_roots
#print axioms terminalOK_from_roots
#print axioms weighted_prefix_from_roots
#print axioms certK_symbolic
#print axioms weighted_prefix_K

end OPL181
