/- Current-pin prerequisite consumer, not new mathematics. -/
import FCSSWSevenNormCore
import FCSSWSevenStateJoin
namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven

theorem literal_migrated_pilot {G : Digraph P7} {c : P7→P7→Hue}
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hw : ∀ i, wordAt (repWord 2) i=c i (i+1)) :
    ¬ (∀ i, G.Adj i (i+1) ∧ ¬ MonoReachable G c (i+1) i) :=
  fun hs => word_refuted hT hNR hs (repWord 2) hw pilotTree pilot_rep_checked

example : checkWord (repWord 2) pilotTree=true := pilot_rep_checked
example : (initWord (repWord 2)).isSome=true := by decide

end FCSSWSevenCert

#print axioms FCSSWSix.no_strict_six_of_at_most_three
#print axioms FCSSWSix.no_asymmetric_six_of_at_most_three
#print axioms FCSSWSeven.no_short_strict_cycle
#print axioms FCSSWSeven.small_tournament_source
#print axioms FCSSWSeven.forward_mono_of_not_prev
#print axioms FCSSWSeven.forced_third_step_two
#print axioms FCSSWSevenCert.empty_valid
#print axioms FCSSWSevenCert.try_reach_actual
#print axioms FCSSWSevenCert.try_arc_actual
#print axioms FCSSWSevenCert.interval_cut_contradiction
#print axioms FCSSWSevenCert.init_word_actual
#print axioms FCSSWSevenCert.check_tree_sound
#print axioms FCSSWSevenCert.word_refuted
#print axioms FCSSWSevenCert.pilot_checked
#print axioms FCSSWSevenCert.checked_child_none_intro
#print axioms FCSSWSevenCert.checked_child_some_intro
#print axioms FCSSWSevenCert.arc_join_check
#print axioms FCSSWSevenCert.reach_join_check
#print axioms FCSSWSevenCert.word_join_check
#print axioms FCSSWSevenCert.digit_encode
#print axioms FCSSWSevenCert.norm_group_covers
#print axioms FCSSWSevenCert.norm_word_of_digits
#print axioms FCSSWSevenCert.literal_migrated_pilot
