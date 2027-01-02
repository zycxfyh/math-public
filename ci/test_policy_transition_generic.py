"""Preserve spent P036 certificate and bind the new exact one-shot separately."""
import plan
from unittest import TestCase
from unittest.mock import patch
class GenericTransition(TestCase):
    def test_separate_certificate_and_same_exact_consumer(self):
        self.assertNotEqual(plan.GENERIC_TRANSITION_ANCHOR,plan.P036_TRANSITION_ANCHOR)
        self.assertNotEqual(plan.GENERIC_TRANSITION,plan.P036_TRANSITION)
        self.assertEqual(set(plan.GENERIC_TRANSITION),{"ci/ordinary_publication.py","ci/publication_p036_append_only.py",
                         "ci/publication_verified_append.py","ci/test_publication_verified_append.py"})
        self.assertEqual(plan.GENERIC_TRANSITION_PLAN_FILES,{"ci/plan.py","ci/test_policy_transition_generic.py",
                        "ci/test_documentation_projection.py","ci/test_readme_manifest_selection.py"})
        with patch.object(plan,"qualify_exact_policy_transition",return_value=True) as call:
            self.assertTrue(plan.qualify_generic_policy_transition([], "base", "inventory", {}))
            call.assert_called_once_with([], "base", "inventory", {},plan.GENERIC_TRANSITION_ANCHOR,
                                         plan.GENERIC_TRANSITION_PLAN_FILES,plan.GENERIC_TRANSITION)
