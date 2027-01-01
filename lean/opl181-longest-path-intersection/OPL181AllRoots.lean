import OPL181KRootFresh
import OPL181MRootFresh
import OPL181RRootFresh

namespace OPL181

theorem all_terminalOK (x : Vertex) (hx : x∈terminals) :
    terminalOK x = true :=
  terminalOK_from_roots cert_K025_root cert_M037_root cert_R032_root x hx

theorem all_weighted_prefix (x : Vertex) (r : List Vertex)
    (hx : x∈terminals) (hn : (x::r).Nodup)
    (hc : (x::r).IsChain (fun a b => b∈neighbors a)) :
    routeCondition x (x::r) ∧ oneArmCondition x (x::r) :=
  weighted_prefix_from_roots cert_K025_root cert_M037_root cert_R032_root x r hx hn hc

end OPL181
