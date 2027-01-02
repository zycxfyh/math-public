"""A separate, single-use exact admission for a two-file lineage policy delta."""
import plan
from unittest import TestCase
from unittest.mock import patch

class LineageTransition(TestCase):
    def test_lineage_admission_delegates_existing_exact_gate(self):
        self.assertNotEqual(plan.LINEAGE_TRANSITION_ANCHOR,plan.GENERIC_TRANSITION_ANCHOR)
        self.assertEqual(set(plan.LINEAGE_TRANSITION),{"ci/publication_verified_append.py","ci/test_publication_verified_append.py"})
        self.assertEqual(plan.LINEAGE_TRANSITION_PLAN_FILES,{"ci/plan.py","ci/test_policy_transition_lineage.py"})
        self.assertTrue(all(v[0]=="M" and v[1][0]==v[2][0]=="100644" and v[1]!=v[2] for v in plan.LINEAGE_TRANSITION.values()))
        with patch.object(plan,"qualify_exact_policy_transition",return_value=True) as consume:
            self.assertTrue(plan.qualify_lineage_policy_transition([],"base","inventory",{}))
            consume.assert_called_once_with([],"base","inventory",{},plan.LINEAGE_TRANSITION_ANCHOR,
                                             plan.LINEAGE_TRANSITION_PLAN_FILES,plan.LINEAGE_TRANSITION)
