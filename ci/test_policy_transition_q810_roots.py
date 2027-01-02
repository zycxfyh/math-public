"""Exact, single-use protected Q810 root policy admission."""
import plan
from unittest import TestCase
from unittest.mock import patch

class Q810RootsTransition(TestCase):
    def test_q810_roots_transition_reuses_exact_gate(self):
        self.assertNotEqual(plan.Q810_ROOTS_TRANSITION_ANCHOR,plan.LINEAGE_TRANSITION_ANCHOR)
        self.assertEqual(plan.Q810_ROOTS_TRANSITION_PLAN_FILES,{"ci/plan.py","ci/test_policy_transition_q810_roots.py"})
        self.assertEqual(set(plan.Q810_ROOTS_TRANSITION),{"ci/publication_verified_append.py","ci/test_publication_verified_append.py"})
        self.assertTrue(all(v[0]=="M" and v[1][0]==v[2][0]=="100644" and v[1]!=v[2] for v in plan.Q810_ROOTS_TRANSITION.values()))
        with patch.object(plan,"qualify_exact_policy_transition",return_value=True) as consume:
            self.assertTrue(plan.qualify_q810_roots_policy_transition([],"base","inventory",{}))
            consume.assert_called_once_with([],"base","inventory",{},plan.Q810_ROOTS_TRANSITION_ANCHOR,
                                             plan.Q810_ROOTS_TRANSITION_PLAN_FILES,plan.Q810_ROOTS_TRANSITION)
