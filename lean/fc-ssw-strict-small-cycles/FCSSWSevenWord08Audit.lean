/- Fresh original-word consumer for the composed representative 08. -/
import FCSSWSevenWordGroup04
namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven

theorem literal_split_word08 {G : Digraph P7} {c : P7→P7→Hue}
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hw : ∀ i, wordAt (repWord 8) i=c i (i+1)) :
    ¬ (∀ i, G.Adj i (i+1) ∧ ¬ MonoReachable G c (i+1) i) :=
  fun hs => word_refuted hT hNR hs (repWord 8) hw wordTree08 word_rep08_checked

example : checkWord (repWord 8) wordTree08=true := word_rep08_checked
example : tryArc word08StateRoot 0 5 0=none := by decide

end FCSSWSevenCert

#print axioms FCSSWSevenCert.word08_block4_checked
#print axioms FCSSWSevenCert.word08_block54_checked
#print axioms FCSSWSevenCert.word08_block55_checked
#print axioms FCSSWSevenCert.word08_edge5_4
#print axioms FCSSWSevenCert.word08_edge5_5
#print axioms FCSSWSevenCert.word08_block5_checked
#print axioms FCSSWSevenCert.word08_edgeRoot_4
#print axioms FCSSWSevenCert.word08_edgeRoot_5
#print axioms FCSSWSevenCert.word08_blockRoot_checked
#print axioms FCSSWSevenCert.word08_init_exact
#print axioms FCSSWSevenCert.word_rep08_checked
#print axioms FCSSWSevenCert.literal_split_word08
