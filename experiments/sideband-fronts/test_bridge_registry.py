# SPDX-License-Identifier: Apache-2.0
"""The baseline and development registry must both be pinned and yield the same record."""
import unittest
from unittest.mock import patch

import bridge
from oscint_cert.api import RegistryError


class RegistryCheck(unittest.TestCase):
    def test_both_pins_enforced(self):
        for name in ("PIN", "CURRENT_PIN"):
            with self.subTest(name=name), patch.object(bridge, name, "0"*64):
                with self.assertRaises(RegistryError):
                    bridge.run()

    def test_disagreement_is_an_error(self):
        with patch.object(bridge, "records_for", side_effect=([{"value":1}], [{"value":True}])):
            with self.assertRaisesRegex(ArithmeticError, "registry transition"):
                bridge.run()


if __name__ == "__main__":
    unittest.main()
