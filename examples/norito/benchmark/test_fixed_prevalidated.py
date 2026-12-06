"""Regression checks for the raw prepared shared-library timing protocol."""
import csv
import json
import shutil
from pathlib import Path
import tempfile
import unittest

from fixed_prevalidated import SIZES, import_three_call, sha, summarize


class PreparedTimings(unittest.TestCase):
    def setUp(self):
        self.workspace = tempfile.TemporaryDirectory()
        self.addCleanup(self.workspace.cleanup)
        self.path = Path(self.workspace.name)/'process-0.csv'
        self.rows = []
        for n in SIZES:
            length = 40+max(1,(n.bit_length()+6)//7)+n
            for corpus in ('ASCII','multilingual'):
                for pair,(r,m) in enumerate([(1,2),(1,1),(2,1)]):
                    self.rows.append(dict(process=0,pair=pair,rust_first=str(pair%2==0).lower(),bytes=n,corpus=corpus,
                                          frame_length=length,output_capacity=length,
                                          operations=max(512,min(250000,32*1024*1024//length)),
                                          rust_cpu_ns=r,makoto_cpu_ns=m,rust_wall_ns=r,makoto_wall_ns=m,guard_sum=0))

    def write(self):
        with self.path.open('w',newline='') as output:
            writer=csv.DictWriter(output,fieldnames=self.rows[0].keys())
            writer.writeheader()
            writer.writerows(self.rows)

    def test_retained_and_durable_public_reports(self):
        self.write()
        work = Path(self.workspace.name)
        image = work/'image'
        image.write_bytes(b'native image')
        reference = {'rlib_sha256': 'reference'}
        identity = {'rust_reference': reference, 'image_sha256': sha(image)}
        digest = sha(self.path)
        results = []
        for style in ('retained', 'durable'):
            stage = work/style
            stage.mkdir()
            name = self.path.name if style=='retained' else f'process-0-{digest}.csv'
            if style=='durable':
                shutil.copyfile(self.path, work/name)
            report = {'build': identity} if style=='retained' else dict(identity)
            report.update(processes=1, pairs_per_process=3, samples=[{'filename': name, 'sha256': digest}])
            file = work/(style+'.json')
            file.write_text(json.dumps(report))
            results.append(import_three_call(file,reference,image,stage))
        self.assertEqual(results[0],results[1])
        report['samples'][0]['filename'] = '../'+name
        file.write_text(json.dumps(report))
        denied = work/'denied'
        denied.mkdir()
        with self.assertRaisesRegex(ValueError,'source filename'):
            import_three_call(file,reference,image,denied)

    def test_equal_samples_and_case_medians_are_ties(self):
        self.write()
        report = summarize([self.path],3)['clocks']['cpu']
        self.assertEqual((report['pair_wins'],report['pair_ties'],report['pair_losses']),(26,26,26))
        self.assertEqual((report['median_wins'],report['median_ties'],report['median_losses']),(0,26,0))

    def test_duplicate_cannot_replace_an_unfavorable_pair(self):
        self.rows[0] = dict(self.rows[2])
        self.write()
        with self.assertRaisesRegex(ValueError,'duplicate'):
            summarize([self.path],3)

    def test_missing_and_invalid_samples_are_rejected(self):
        self.rows.pop()
        self.write()
        with self.assertRaisesRegex(ValueError,'missing'):
            summarize([self.path],3)
        self.rows[0]['rust_cpu_ns'] = float('nan')
        self.write()
        with self.assertRaisesRegex(ValueError,'invalid raw time'):
            summarize([self.path],3)


if __name__ == '__main__':
    unittest.main()
