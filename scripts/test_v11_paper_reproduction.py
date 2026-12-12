import json
from pathlib import Path
import tempfile
import unittest

from v11_paper_reproduction import load_ledger, matrix, summarize


class PaperReproductionTests(unittest.TestCase):
    def test_released_scale_and_workload_order_repeated_ten_times(self):
        cases = list(matrix())
        self.assertEqual(len(cases), 240)
        self.assertEqual(len(set(cases)), 240)
        self.assertEqual(cases[0], (6, "reachability_1", 1))
        self.assertEqual(cases[-1], (16, "all_properties", 10))
        for repeat in range(1, 11):
            self.assertEqual([(pods, group) for pods, group, r in cases if r == repeat],
                             [(pods, group) for pods, group, r in cases if r == 1])

    def test_ledger_rejects_duplicate_and_changed_inputs(self):
        config = {(6, "reachability_1", 1): {"input_sha256": "source"}}
        row = dict(pods=6, group="reachability_1", repetition=1, input_sha256="source",
                   manifest_sha256="manifest")
        with tempfile.TemporaryDirectory() as directory:
            ledger = Path(directory) / "timings.jsonl"
            line = json.dumps(row) + "\n"
            ledger.write_text(line)
            self.assertEqual(list(load_ledger(ledger, config, "manifest").values()), [row])
            with self.assertRaisesRegex(ValueError, "changed"):
                load_ledger(ledger, config, "other-manifest")
            ledger.write_text(line * 2)
            with self.assertRaisesRegex(ValueError, "duplicate"):
                load_ledger(ledger, config, "manifest")

    def test_failures_remain_in_accounting_but_are_not_averaged(self):
        row = dict(pods=6, group="reachability_1", status="completed", wall_seconds=2,
                   reported_total_seconds=1.8, reported_preprocessing_seconds=1,
                   reported_max_netkat_seconds=0.3, reported_total_minus_preprocessing_seconds=0.8)
        result, = summarize([row, dict(row, status="failure", wall_seconds=500)])
        self.assertEqual((result["attempts"], result["successes"]), (2, 1))
        self.assertEqual(result["metrics"]["wall_seconds"]["mean"], 2)


if __name__ == "__main__":
    unittest.main()
