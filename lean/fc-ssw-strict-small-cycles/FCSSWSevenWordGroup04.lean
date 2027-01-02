/- Replacement for the frozen monolithic word08 module: exact joined check. -/
import FCSSWSevenNormCore
import FCSSWSevenWord08JoinRoot
namespace FCSSWSevenCert

def wordTree08 : ProofTree := word08TreeRoot

theorem word08_init_exact : initWord (repWord 8)=some word08StateRoot := by decide

theorem word_rep08_checked : checkWord (repWord 8) wordTree08=true :=
  word_join_check (repWord 8) wordTree08 word08StateRoot word08_init_exact word08_blockRoot_checked

end FCSSWSevenCert
