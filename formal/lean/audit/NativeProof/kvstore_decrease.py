"""Check kvstore descent, history updates, map refinements and bucket operations."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

import byte_reserve
import demo_execution
import layout_cases
import wide_reserve
from get_allocation import check as check_get
from linked_reports import compare_coverage
from linked_goals import fill_theorems, lean_environment, observer, prove_module, verified_statements

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
# Exact production Defs, including the guarded descent proof inside replay.
DEFS = "27da3d89136b288436ff24e40d3fa302ee4b05ea489aa6ea236198d514a80f7e"
# Ordered ID, class and digest rows for each local source module.
STORE_INVENTORY = "c36d308e8dd93b91d72417823553fa122502d6253d9c0cb7913e2b35d0056621"
MAIN_INVENTORY = "34f64d727efe9605be88ed53913b008f08b9f9156a96b2abcb3f20f2763460bf"
# Includes the ten return goals already pinned in LOOKUP and RETURNS.
MAP = "collections::collections::HashMap<string::String,Vec<u8>>"
MAP_INVENTORY = "07c6bbe868dfbf0a0b9e3788b6eeac7102a8fd9d932e03662d783e95a593505c"
# The rules-2 digests include Defs. Both view and origin now take the
# underlying Store record together with its table validity predicate.
REFINEMENTS = {
    "view": "87288075403d34cc1683e8955c02d342f7d38cee8afad9a2ef2033021d7ee4d2",
    "restore": "f18655ccb360d43f431360fde61c691ba54e5ac2b114b75c3705234db19050ab",
    "replay": "45f53055dd8aebd7985dc01aad135025926f0f563afdb0e69bb28701a57e5aa1",
    "origin": "223b14f1331a56473080e9e2b6bcb83b362d235269f20e7ae751369c3fadacd2",
}
# All obligations of next_depth and push_node, the original replay edge,
# the constructor equation and both inverse map updates.
HISTORY = {
    "replay#d.termination.1": "f70705bf9e2681487281b1eceaea82d397642849b9d85e2867d605701b06469c",
    "replay_one#d.lemma.1": "c086abfee747cc8eb8ba36892c8b70531971cf93b675fe38d83a2554fdfa96ee",
    "rollback_insert#d.lemma.1": "94c38762354c82618246a933df84b492c2570de6dd46971c38c1bd21cbb84ce5",
    "rollback_delete#d.lemma.1": "f747d3da2e1b8274daab5637a6864f8fe22cf311dfd9d5c95ef32f266cb8c5d7",
    "next_depth#d.spec_wf.1": "dd3d37b071919ca85b38b4bb8348643e66a453d1c64e58c5cc6b11a538a09257",
    "next_depth#s2.variant.1": "536d6568dd05c9a84facef4a2f46682b0e00e97bc52a726a9ce661bdd151b978",
    "next_depth#s9.overflow.1": "a5b4a67387c5e5b1b7d7daddd9784d357f52d176b58a8c0a85e5feb40af477be",
    "next_depth#s13.postcondition.1": "6c6b7fa41128e9b577e6291f92cab00f1d0209397dc8077baae0170173d6e440",
    "push_node#s2.refinement.1": "bcdf3c457cf6c21cc8816d0f23377d64c41d40da3a8b89ef7df18dabfd20b1ad",
    "push_node#s4.assert.1": "c14f7cbdb7e23c6ea49d55d09dab8328c52156088e9f6db58a303c813230302f",
    "push_node#s6.refinement.1": "798cf9a185d5da5ed68dfe27c57cb9427a77ab8f7cff6f382e36d4415af43ae4",
    "push_node#s9.refinement.1": "60d6ada587545172bfeaa4fe5b258f6b2f5404a0fdb93e52bcea52c97d5cf631",
    "push_node#s10.postcondition.1": "cebeb4113ab4f094b2123f6879083f0f65964c4fdedbea13c294ebb5db88d711",
    "push_node#s10.postcondition.2": "2947797e6436a2a9407e64d73563976a9071f5ddf4ce0e5feb08c7647a62cb82",
    "push_node#s10.postcondition.3": "03feb736e0d295a1045e613bcf3c83cfab3f5d3c242686a93600f63fc39ddb1f",
    "push_node#s10.refinement.1": "ab454a6f104acf7898f02758b77600c5ef1e1e316b25def19c7314b2438127d2"
}

# The two search lemmas and both return sites of the owned lookup.
LOOKUP = {
    "collections::table_hit#d.lemma.1":
        "630e5e89663a380e5198151ea0145ba90c25de5b5080c99608eeb7c10763fa24",
    "collections::table_miss#d.lemma.1":
        "4053c58a1157ba9d26ff72d9d5337a5a8db33669c7863d96d86958c363d0b77a",
    "collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s18.postcondition.1":
        "0c77b26e3554709acde5eacb93db200cf0e0b486778035ae48f447d2626b20ab",
    "collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s29.postcondition.1":
        "f0cc5862ddabab8df08839bb3520b4ac661ea60e6935d9bc80847eb70ed57c6f",
}


# Each pair of table lemma conclusions is proved from its incoming premises.
# The method proofs then check the generated result branches and moves.
WRITES = {
    "collections::erase_table#d.lemma.1":
        "51a01f289cf26a733287a6125dd1f17126d63c45df336857123ec41bdec85dcc",
    "collections::erase_table#d.lemma.2":
        "74d96922ae3c67461574afab27b7533102b7efcb0e3eee928ebc5f6cb49e86f3",
    "collections::pushed_table#d.lemma.1":
        "ba7a86c4c61ab92f77d78df0cd1a662d692ffcdcc482f5f35ceb6612f736e9aa",
    "collections::pushed_table#d.lemma.2":
        "003327b7d278beb29422c2cfd0c801f390865facdce07f398bee9a2fd7f59549",
    "collections::replaced_table#d.lemma.1":
        "dce902a06798868f291f9baf04d60744f088a17a4e6143f942793d4df4b3aba7",
    "collections::replaced_table#d.lemma.2":
        "50751b68cfd7cebac295b660a9f51917b684f0de30dcce1ed6b29d51df2fd2f0",
    "collections::table_equal#d.lemma.1":
        "72ed91be1f5c1a39fcf316b792740cd95459e5341c1eb2ef7e4571261aa1acd4",
    "collections::table_equal#d.lemma.2":
        "5a78d6c3b865a9f7413f9fa81551a741ab134dbde84e1cb127d135b308a00f82",
}

RETURNS = {
    "collections::collections::HashMap<string::String,Vec<u8>>::remove#s20.postcondition.1":
        "ef589f41e984f689993218fd2b751eaa1d08127ed6c70d4c694f8d54f44aa06b",
    "collections::collections::HashMap<string::String,Vec<u8>>::remove#s20.postcondition.2":
        "373a8d586286b4ca4f9692f9c79f37d469c502cdfafb1eded172806592a34d1f",
    "collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s24.postcondition.1":
        "1e741343d841e8e91de189ea2b9ff7b3abd0f79aa56ecae488801b4e58b40add",
    "collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s24.postcondition.2":
        "0887c192fd824e759aae4442c7176d1b0c8805773b9fd44a862db96f4f47b0e4",
    "collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s24.postcondition.3":
        "34b8accd2034b5d99b7a58c71218a97ddf2345c3d3d5e04b38c1712549147f94",
    "collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s29.postcondition.1":
        "56ff6d177926e87f3ed3bcd693b90db850208717ea2a306cdeb7b12508f04e4b",
    "collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s29.postcondition.2":
        "b415d47ae7a9a1226c136c982c72a480ccaa33b7026dc5ae2bfe207fab8b8b1e",
    "collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s29.postcondition.3":
        "7898254317c0180597dbe11900ca51e26ac8ed32d209442a27468c34fafae95f",
}

# Pin every goal from the selected map and sequence helpers, including bounds.
UPDATE_LAWS = {
    "collections::insert_commute#d.lemma.1":
        "6744ed334b04a94c9987bfa243f187689d43e17de47e381b6bbcfd617c3b86c6",
    "collections::insert_overwrite#d.lemma.1":
        "665319e38261c43aa2088ce8b05fcf94cd3fced0b2906f17570b6a885f62db39",
    "collections::remove_commute#d.lemma.1":
        "0cc467e79bf797770da0c038a5f1d6654f67abf0b4d4cdb994e1dbf149d9129a",
    "collections::remove_override#d.lemma.1":
        "db5e46aea5d18be9de4717947b39254b21d1695e6914822ce133d7c71be6f533",
    "collections::remove_absent#d.lemma.1":
        "5ea8b611b5d22a3d2ac3fbf9945aa05591d5af7d40d4bc47d5c43b43d13c69b2",
    "collections::insert_here#d.lemma.1":
        "e791fd28a0091563499be1056de608d84f8713663a6f1c9c95d66397da76c945",
    "collections::insert_here#d.lemma.2":
        "1c250ba761781cc3bf039c791658d2d54c6684abe00c943ec61e2c51f39e0ce7",
    "collections::insert_unrelated#d.lemma.1":
        "1a66fbf726b03b305a3230c5be3319e5946306c75f886a99be1ac034dbcd36ef",
    "collections::insert_unrelated#d.lemma.2":
        "77578d769bd573b7bdc2ffa0e68c430757d5af989c260905b309f1bd03881910",
    "collections::empty_has_no_key#d.lemma.1":
        "dd09f30c79e9d868d15573d97050d6d2801a02652406d5c26fb599dfb63d2138",
    "collections::other_key_stays_absent#d.lemma.1":
        "d3b170cb671f3e0305f0a33359ca64856b13faaa2b66f2dbb14f56b86f96a39f",
    "collections::remove_new#s1.precondition.1":
        "71a7299ba3b16a0ee33f73129da69622265b71cbd5369ced4a0c54e511544720",
    "collections::remove_new#d.lemma.1":
        "e5b17723337485ec3595d70fa689d88afc9b9c5077a4ae2d8ff1d13ee682ba5c",
    "collections::concat_length#d.lemma.1":
        "c7e819aa5a3cad03ae59647292446f3d4a95b3440ab6e84d8445675c15dfc1c0",
    "collections::concat_before#d.spec_wf.1":
        "4d83d24fc81620521a6a64d24d23592bd3df176b0b3d191202bb7e73e13145a1",
    "collections::concat_before#d.spec_wf.2":
        "a83860d57d8495d689f348e44bb3c9e2b8f94dab5a33ed43fa17b3a53779fbd4",
    "collections::concat_after#d.spec_wf.1":
        "c8c8d7d647490f972afd71e7671417e6c76db2b4226f58756bcc124711a59294",
    "collections::concat_after#d.spec_wf.2":
        "8e960aa262a15d9b2fbbc1e3ccb51f15255ac5a55b0f233d58dc513a6d4dbbfd",
    "collections::concat_before#d.lemma.1":
        "5c540c996d096ad9397d75768a449212537830056d9d476c4d57941bb4befc98",
    "collections::concat_after#d.lemma.1":
        "5a31018385f0db3782fa6c5d1843e49318ba1156598b2100bfe1ecdcb33a3488",
    "collections::last_after_push#d.lemma.1":
        "75c61433a61e108f95e6171dd6c125c6b6882b579ddb12c41adce2b0357468c4",
    "collections::last_after_push#d.lemma.2":
        "3fd7adbe826d3b09f48937bdedc8a96beafdb7199feff1aeba9fb1bad2724114",
    "collections::last_after_push#d.spec_wf.1":
        "b45828785e23601e2d940bbeba164e59919a73f0a42fbad01c24496365135c18",
    "collections::prefix_after_push#d.lemma.1":
        "83eda4a82477bafd483e938142dac785177197e64c53c178a66e9a54759335b8",
    "collections::prefix_after_push#d.spec_wf.1":
        "6b5f1e84a0ea937d39002a537791380b0ca006a6dc1af936db329c56e825b8f6",
    "collections::prefix_after_push#d.spec_wf.2":
        "144859e7f786b406a32534cfd6b10896ce14290ca02b8f32d24f4867e814090c",
    "collections::sub_length#d.lemma.1":
        "70f37bc048e2257622a0a3d675a62bc53a99d5a149dbac6debf1e2edad0d2db3",
    "collections::sub_length#d.spec_wf.1":
        "f128893d55517db0d17db91d8f7be3feaa7e10f5658f889a9091c32fc5ab639b",
    "collections::sub_index#d.lemma.1":
        "c3306b306f4b3b5fb130d337dd35e1e0ec0bd4fd57c8604dadabd0fe3cf6f825",
    "collections::sub_index#d.spec_wf.1":
        "d86cf03f14d755f9944b7b474238ad837db12e8a85b9892cf92756c5cd8ed679",
    "collections::sub_index#d.spec_wf.2":
        "7d2663fdf98067d555008e40121bd3442dd9cead8c906ecfca9f8aad6498b37c",
    "collections::sub_index#d.spec_wf.3":
        "aad789d747aca1a4803b3507e83685ce04908ef9716ab940292033f3333b6164",
    "collections::sub_index#d.spec_wf.4":
        "491488dc19ce7adb786ae3b6cdd9687f2efdec5599e6a34019e67646acc43270",
    "collections::same_entry#d.lemma.2":
        "2ff2fd06af29f26b0566e3ccaea11a3b1eaa891db08376e49e0aedb69c858e0a",
    "collections::same_entry#d.spec_wf.3":
        "84b9a514d41fc17396e13895ef0b6ca18cbfa3f1e793849b1035ae9e3d86c81b",
    "collections::same_entry#d.lemma.1":
        "35647791c838ca22a2f48033568f6f6d836e74ad813921b0284c7c4f3a09bdb5",
    "collections::same_entry#d.spec_wf.1":
        "ee68cccc122ea02727e9bc3f61a5e1790855df512e90b53b088a681b062cb371",
    "collections::same_entry#d.spec_wf.2":
        "2b4c64822a0737c99e2454f373e38d3b59b17b7878f94ce1c93ac82c7222842f",
    "collections::other_entry#d.lemma.1":
        "cd059d84e9d0d7b7dca634f9039ad894b5c4ffa67dcd1e015453522916109314",
    "collections::other_entry#d.spec_wf.1":
        "f0f0699a0ce8b654adfaa4fc4cbb3535a48b071cb73e59649a77a32dff6175d3",
    "collections::other_entry#d.spec_wf.2":
        "18c52c7d84bc657cea6ddb724b1c81b94fc0c5e392422938ca9e97c49c5c9c51",
    "collections::other_entry#d.spec_wf.3":
        "09843b61d7b6cb1c4522c006a26ff53e97d98b44ce3c2b3777711a9b4110aa8a",
    "collections::same_cell#d.lemma.1":
        "be0a2fc5094188762cb4352e33f12603be463bf9d48063c26629d878ccb85c11",
    "collections::same_cell#d.spec_wf.1":
        "d9f5a7ff427f85db2f68366960b4884094131a12b19ed32818251a637142f20e",
    "collections::same_cell#d.spec_wf.2":
        "5a736c31b89ea6f245892327496c63b4cfa2bc5b789997666cf284db0b939c42",
    "collections::other_cell#d.lemma.1":
        "7bf6710ec712901ead5436c9692294425634974f56c2d57877b87b1e09af14d1",
    "collections::other_cell#d.spec_wf.1":
        "d88bf3033cce426c297cddc553f2cb3a32105caa4b9ab68ad67bb7d8c18a19d3",
    "collections::other_cell#d.spec_wf.2":
        "e9fb59e7d916683ac257b7062328d42abbfadee4381a67300e4ff026316f79b8",
    "collections::other_cell#d.spec_wf.3":
        "1b66fecf1ba680f06a486196a934cf7989daf9c6a2b97abc03ef4452bca5377f",
}

# Final put and delete returns, their assertions and result lemma applications.
RESULTS = {
    "kvstore::failed_put#d.lemma.1":
        "e31192593e84f591c93970c7605d8a3c1ae49491c692760faada8b1541b8b0ff",
    "kvstore::successful_put#d.lemma.1":
        "3ec8e3e6efd2a1229781da99bf87d8388b9904683e225a08991f00b426ce9ca2",
    "kvstore::delete_result#d.lemma.1":
        "b28b0d381308e21ac50558de741e61d8677a9d8bd23e356a5308a1bb2980a4c4",
    "kvstore::delete_result#d.lemma.2":
        "4f5defc3c65c15b6fdc9a1e5851f979ce5b7d55f2fa7013d8f25fddbd3596e2d",
    "kvstore::put#s62.precondition.1":
        "1e4ec3cea58ab86fa55b1584a3a9661525f5d5fc7ebe1f1f5dc12c3f35389366",
    "kvstore::put#s65.refinement.1":
        "6a89e9b034f0ab9ae5fcd0871743baaad70b47a6d59fe5736ccf4c390f943ef0",
    "kvstore::put#s65.postcondition.1":
        "a82887397107296e920420b4449a30dc9fd319c96e3bc6e161870c4b4d7c2afb",
    "kvstore::put#s65.postcondition.2":
        "3d072323ccfbef96f5fc7940adf7ac9bca95b364796e6207477912e7e242dbba",
    "kvstore::put#s65.postcondition.3":
        "dc6f32a67ed842df4a0fb40bc439c41aad17dcc8f012995d36853b7f2ed7d555",
    "kvstore::put#s65.postcondition.4":
        "a23d061f237fbe628ecaea273370b358a919890522ff435219ef291222de1ba2",
    "kvstore::put#s65.postcondition.5":
        "5c622d7d74eff7e2e41878f71513260561ad6eabb2e83ca2486d53b17a27807b",
    "kvstore::put#s65.postcondition.6":
        "93118500e8a35e6e8d8782b1e37c2b55deab4b8ee0ba8402656a9a3bd1206095",
    "kvstore::put#s69.assert.1":
        "48d3143b1429e305cac4c7c47cdc46ee3ff742fcab73bf1512c88bb31590112d",
    "kvstore::put#s71.precondition.1":
        "701c903b3a8430aee267a630c79e44822c1873955d7e63c130cd9763feea7cf5",
    "kvstore::put#s73.refinement.1":
        "2021ab939913292a5b54e95607587fdcb34afd479435cf1c81f0091f87aa98fa",
    "kvstore::put#s73.postcondition.1":
        "798c9d2c37f49939d38f03e97e101a82969558ce275906cf37957d7d9a457971",
    "kvstore::put#s73.postcondition.2":
        "bf2f053f7c432368d87261758e9f3966b5eb54229b75116b206fbca05579f78c",
    "kvstore::put#s73.postcondition.3":
        "4348ea95b693cd1e385e262f6ac3c685e5d4bceea8e6388a6407e2ddf22a1a7c",
    "kvstore::put#s73.postcondition.4":
        "19baf2e990f4e1db83005bdd00c2fb847455f64828bccbf75172f011c2fd1f72",
    "kvstore::put#s73.postcondition.5":
        "7d2f751ec869f9f26a552637a8dd2c1f38204f8c654993aba1f061316c38d570",
    "kvstore::put#s73.postcondition.6":
        "342d41a079d06bb9467df50683a35fd97578fb6e302f1efb0751796b986c1b2a",
    "kvstore::delete#s43.assert.1":
        "dce18c46adcf37684154da4c3a40fd80c2d5cb4c3b17c9c841bfc9cfaa89a043",
    "kvstore::delete#s52.precondition.1":
        "94a15d9e6ba762799a2ce80c969d782a9b3289efcf45bb70fea4187553a84afe",
    "kvstore::delete#s52.precondition.2":
        "84b8a29c91a70d8f94380aeaf5336f0144df9e7ff55de8da9c8a71d666a84f5e",
    "kvstore::delete#s52.precondition.3":
        "d2cdef53fa8a8e0248a1770cea7afb0a400ef81bf10e9b34c52a22c02571e90b",
    "kvstore::delete#s54.refinement.1":
        "01b08576c8373cd1e877cc960d2bb5e683cb9dd12acb0bf1ccbeab357761871e",
    "kvstore::delete#s54.postcondition.1":
        "31931cf63e6ab3aca7b66f03927f50bbb9d0f03603565a057c286187f6477e1d",
    "kvstore::delete#s54.postcondition.2":
        "7799be403e1d290139d34bc291d1803b7f72a4b623575908f9a1d322020f34dc",
    "kvstore::delete#s54.postcondition.3":
        "87621e1758b5986cba0b0655ccf99e3a6c43f7134b7eac4ebe91893f55d33e3d",
    "kvstore::delete#s54.postcondition.4":
        "8e2510cc91354ed6564e1f6759cf91cf3bb62fd242e20a542d2c85149fd44d1c",
}


# Each pin covers the ordered (ID, goal digest) pairs for one early return.
# put can fail on depth, both key copies, byte copy, lookup and node allocation.
# delete omits the byte copy and lookup. All ten paths precede the first write.
EARLY_RETURNS = {
    "kvstore::put#s4": "3e24722c25e1b2a20be3ce96df0d353698a445375c789020b157a0fde77a4877",
    "kvstore::put#s10": "be317918ac675230f9748316989110d2360f29e39a45bbef1c9ef78e7510b5e3",
    "kvstore::put#s17": "280d76706a3578e066698faf0fed3f0b4f08b9093bd15a2b35656f0e174ad147",
    "kvstore::put#s25": "bc29b1ddb6551ba17f74a26841b138265ea6ec082d1b0f311bf940a5cbc209b3",
    "kvstore::put#s36": "7b7db3bc6cf7ddfc3905b2a69cc9edbe4a3d88a71bccdd9f4801a6189896b90a",
    "kvstore::put#s48": "bf24090ffc6f8d76246923d6c9a6aab6d968c881deb8f7a287acace5cf965891",
    "kvstore::delete#s4": "9d8c3e89238f66b927cea9b90d4a178760070fdaff59643993fbd51271c36561",
    "kvstore::delete#s10": "e4ecedd045aeed3e2c22e69e987a9612ddf7fa63dd2be0dee85e0420c7280be0",
    "kvstore::delete#s17": "7d0925bd2c7990e46d3d42c6abc93a665c365130a305f90b7acfd52b615fd4d7",
    "kvstore::delete#s29": "d040e1a4cccebed01b170f2306959bae49a9df7b79b2f5d30539fc907da8f6c9",
}


# All 42 rules-2 goals of the nine linked collection examples, including
# literal preconditions, value well-formedness and forbidden observations.
COLLECTION_EXAMPLES = {
    "collections::@example1#d.example.1": "7f78796075d8eb07934ff2301c8d5052977b368a834cd11f90cf88a81f999252",
    "collections::@example1#d.example.2": "3707b0b5213cb71668433d615aacd8532c15d964408d89130f040615d83951a5",
    "collections::@example2#d.example.1": "797019e6e4487402b94a430e3e8001c66ac9b03e1162c5638881722dcd6cbefd",
    "collections::@example2#d.example.2": "d3dd3379a9f9e48d2fb912a2490e875599e088156aa0e5287ce5d4b0aa3da7b1",
    "collections::@example2#d.spec_wf.1": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example3#d.example.1": "48bf509a55739d69fc0e56288b090f8e4d35d7a417e0f7c9133182e0c07f641b",
    "collections::@example3#d.example.2": "74fc151f420c83a85306365ffb9f00b96cfd6773e673af3a502e3f4911bcc5a5",
    "collections::@example3#d.example.3": "9f4480629d8cfe03ccceeb52b4ff7ba39836e241639da504f913aaff67faf1d8",
    "collections::@example3#d.spec_wf.1": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example3#d.spec_wf.2": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example4#d.example.1": "f91955d0c0aed4b982b2c41c852cd1fe5e9ff44560adb0e6859511b1931af078",
    "collections::@example4#d.example.2": "74fc151f420c83a85306365ffb9f00b96cfd6773e673af3a502e3f4911bcc5a5",
    "collections::@example4#d.example.3": "85c604c6866cfc7537d0a93e893509a80ff94981e695f0db05565d72b60f04a0",
    "collections::@example4#d.spec_wf.1": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example4#d.spec_wf.2": "eb180b035d1559698fd03b83d720ddb1915d34d6782dedcedc3867d0e5180d06",
    "collections::@example5#d.example.1": "1c9346d66209ebf5ffb19803a761cd07a9f14a41e172a34db822e77657041f86",
    "collections::@example5#d.example.2": "5e4eb7ec1578a95be5c937bda8888db80051f14d5a7d37cebb07190fad06adfa",
    "collections::@example5#d.example.3": "2f6d4fc65f3436f40bee14416b8b8a59c7328bcda16f9f7ae328b5d996b8f7c2",
    "collections::@example5#d.spec_wf.1": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example5#d.spec_wf.2": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example6#d.example.1": "cb9bd88ccfe8b3a3e98ff93a620c28216fd6bd7759455da2697cfbff255964b2",
    "collections::@example6#d.example.2": "74fc151f420c83a85306365ffb9f00b96cfd6773e673af3a502e3f4911bcc5a5",
    "collections::@example6#d.example.3": "a791aabb5873239f070c57eb791277133ed55cd2a04ec2fb1787e4dffa355168",
    "collections::@example6#d.spec_wf.1": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example6#d.spec_wf.2": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example6#d.spec_wf.3": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example7#d.example.1": "5637561174ec8a51347ae3405d0b37d900824cd7687cd9864f00b5ca0a754fd7",
    "collections::@example7#d.example.2": "74fc151f420c83a85306365ffb9f00b96cfd6773e673af3a502e3f4911bcc5a5",
    "collections::@example7#d.example.3": "f904b896ba55d54524c6fd76c7ec3106b64534f9983455b3c4b6682f00555545",
    "collections::@example7#d.spec_wf.1": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example7#d.spec_wf.2": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example7#d.spec_wf.3": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example8#d.example.1": "917ed77fa9e593feca2a2b8d008792847a576e9329e1ca566ba2468abe873bed",
    "collections::@example8#d.example.2": "74fc151f420c83a85306365ffb9f00b96cfd6773e673af3a502e3f4911bcc5a5",
    "collections::@example8#d.example.3": "2fb86e83d474fc44d21b37b57ffd69007501e80042dfb923bf1831186c6e05be",
    "collections::@example8#d.spec_wf.1": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example8#d.spec_wf.2": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example9#d.example.1": "7b4f48de0d65b232cc9c72e7f1f36d127bebd0dca50fb7f10b130c7692c199f0",
    "collections::@example9#d.example.2": "74fc151f420c83a85306365ffb9f00b96cfd6773e673af3a502e3f4911bcc5a5",
    "collections::@example9#d.example.3": "4796da13f250d0303d0a0654d257aa48e7da1a9dbbd0f076dd0a351fe38a3f8a",
    "collections::@example9#d.spec_wf.1": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
    "collections::@example9#d.spec_wf.2": "45e8b69f1152e79bf0d3590bba2ea316e101bbf882ec3ffb4c7e379398b2dc5a",
}


def observe(work, release):
    exe = observer(work, HERE / "kvstore_decrease.rs", release, execution=True)
    dirs = ["examples/0.2/kvstore/src", "std/collections/src", "std/text/src"]
    files = [file for directory in dirs for file in sorted((ROOT / directory).glob("*.mkt"))]
    raw = subprocess.check_output([exe, work, *files])
    if hashlib.sha256(raw).hexdigest() != DEFS:
        raise ValueError("review the changed production kvstore declarations before checking descent")
    return raw.decode("utf-8")


def statements(work, definitions, template, goals, directory=HERE):
    rows = []
    for item, expected in goals.items():
        digest, statement = (work / f"{item}.goal").read_bytes().decode("utf-8").split("\n", 1)
        if digest != "sha256:" + expected:
            raise ValueError(f"review the changed {item} statement in {template}")
        rows.append((item, digest, statement))
    return fill_theorems(directory / template, verified_statements(definitions, rows))


def exit_suffixes(method):
    count = {"put": 6, "delete": 4}[method]
    return ["refinement.1", *(f"postcondition.{i}" for i in range(1, count + 1))]


def early_returns(work, definitions):
    proofs = []
    for prefix, expected in EARLY_RETURNS.items():
        method, site = prefix.removeprefix("kvstore::").split("#")
        suffixes = exit_suffixes(method)
        rows = []
        for suffix in suffixes:
            name = f"{prefix}.{suffix}"
            digest, statement = (work / f"{name}.goal").read_text(encoding="utf-8").split("\n", 1)
            rows.append((name, digest, statement))
        pairs = "".join(f"{name}\t{digest}\n" for name, digest, _ in rows)
        if hashlib.sha256(pairs.encode()).hexdigest() != expected:
            raise ValueError(f"review the changed return obligations for {prefix}")
        checked = verified_statements(definitions, rows)
        # Each template gets the complete original statement at this site,
        # including its distinct SSA bindings and incoming path conditions.
        slots = {suffix: checked[f"{prefix}.{suffix}"] for suffix in suffixes}
        proof = fill_theorems(HERE / f"Store{method.title()}Early.lean.inc", slots)
        ns = f"NativeProof.StoreEarly.{method}_{site}"
        proofs.append(f"namespace {ns}\n{proof}\nend {ns}\n")
    return "\n".join(proofs)


def store_inventory(work):
    """Read the pinned scope shared by the proof driver and the coverage comparison."""
    inventory = (work / "inventory.tsv").read_bytes().splitlines(keepends=True)
    pending = {}
    for module, expected in (("kvstore", STORE_INVENTORY), ("main", MAIN_INVENTORY), (MAP, MAP_INVENTORY)):
        rows = [line for line in inventory if line.startswith(f"{module}::".encode())]
        if hashlib.sha256(b"".join(rows)).hexdigest() != expected:
            raise ValueError(f"review the changed {module} module inventory")
        for line in rows:
            name, _, digest = line.decode().rstrip("\n").split("\t")
            if name in pending:
                raise ValueError(f"duplicate store obligation {name}")
            pending[name] = digest.removeprefix("sha256:")
    return pending


def remaining_store(work, definitions, templates=HERE):
    """Partition the store, its callers and the complete public HashMap operations."""
    pending = store_inventory(work)
    # Account for the separately pinned proofs, including templates reused
    # at multiple early exits. A second use of any ID must fail.
    checked = [f"kvstore::{item}#d.refinement.1" for item in REFINEMENTS]
    checked.extend(f"kvstore::{item}" for item in HISTORY)
    checked.extend(RESULTS)
    checked.extend(item for item in LOOKUP if item.startswith(MAP + "::"))
    checked.extend(RETURNS)
    for prefix in EARLY_RETURNS:
        method = prefix.removeprefix("kvstore::").split("#")[0]
        checked.extend(f"{prefix}.{suffix}" for suffix in exit_suffixes(method))
    for item in checked:
        if pending.pop(item, None) is None:
            raise ValueError(f"unknown or repeated store obligation {item}")

    proofs = []
    for part in ("Read", "Bytes", "Copy", "Restore", "Popped", "OriginWrites",
                 "WriterSteps", "Undo", "PublicExamples", "UndoExamples", "WriteExamples",
                 "Caller", "CallerUndo", "Demo", "MapView", "MapGet", "MapInsert", "MapDelete"):
        template = f"Store{part}.lean.inc"
        source = (templates / template).read_text(encoding="utf-8")
        goals = {}
        for item in re.findall(r"^theorem \w+ : @(\S+)@ := by$", source, re.MULTILINE):
            if item not in pending:
                raise ValueError(f"unknown or repeated store obligation {item} in {template}")
            goals[item] = pending.pop(item)
        proofs.append(statements(work, definitions, template, goals, templates))
    if pending:
        raise ValueError(f"missing store proof for {next(iter(pending))}")
    return "\n".join(proofs)


def witnesses(source):
    name = "def m_kvstore.sf_replay "
    before, rest = source.split(name)
    declaration, _ = rest.split("\n\n", 1)
    params, body = declaration.split(" : (List Int) → Option (List Int) :=\n  @dite ((List Int) → Option (List Int)) ")
    domain, _ = body.split(" (Classical.propDecidable _) (fun g0 => ")
    node = "MakotoPkg.m_kvstore.T_07b6669656c647323556e646f4e6f64657d"
    imports = "import Makoto.V2\nimport Makoto.Proof.Seq\nimport audit.NativeProof.AxiomCheck\n"
    # The theorem is independent of replay. Its only extra hypothesis is the
    # equality that the Some pattern provides when the branch is reached.
    proof = f"""theorem replayEdge {params}
    (g0 : {domain})
    (b0_n : {node}) (branch : x0_u = some b0_n) :
    0 ≤ m_kvstore.sf_depth_of x0_u ∧ m_kvstore.sf_depth_of b0_n.f_rest < m_kvstore.sf_depth_of x0_u := by
  have node := g0.2 b0_n branch
  have inv := node.2
  have bound := node.1.2.2.2.1
  rw [branch]
  unfold m_kvstore.sf_depth_of
  cases link : b0_n.f_rest <;> simp [link] at inv ⊢ <;> omega
"""
    # Check all production declarations verbatim, before introducing the
    # independent edge theorem used in the refinement proof of unwind.
    check = imports + source + "\nnamespace MakotoPkg\n" + proof + """
end MakotoPkg
run_cmd do
  checkNativeProofAxioms ``MakotoPkg.replayEdge
  checkNativeProofAxioms ``MakotoPkg.m_kvstore.sf_replay
"""
    inverted = imports + before + proof.replace("f_rest < m_kvstore", "f_rest > m_kvstore") + "\nend\nend MakotoPkg\n"
    # Let a child have the same depth as its parent, changing only the
    # incoming guard. The production decrease must then fail at its leaf.
    strict = "b0_r.f_depth < w0.f_depth"
    if declaration.count(strict) != 1:
        raise ValueError("expected the strict depth comparison in the emitted replay guard")
    weak = imports + source.replace(declaration, declaration.replace(strict, strict.replace("<", "≤")))
    # Reuse the precise emitted guard. The history step is false for arbitrary
    # inputs outside this domain, where replay returns its default value.
    check += f"""
namespace NativeProof.StoreOrigin
open MakotoPkg
def admitted {params} : Prop := {domain}
end NativeProof.StoreOrigin
"""
    check += (HERE / "StoreTable.lean.inc").read_text(encoding="utf-8")
    check += (HERE / "StoreOrigin.lean.inc").read_text(encoding="utf-8")
    return check, inverted, weak


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="use release-mode Rust libraries")
    reports = parser.add_mutually_exclusive_group()
    reports.add_argument("--coverage", type=Path, metavar="REPORT",
                         help="compare the complete goal list with a kvstore proof-coverage JSON report")
    reports.add_argument("--coverage-only", type=Path, metavar="REPORT",
                         help="compare the JSON report and check statement identities without running Lean")
    parser.add_argument("--kamotsu", type=Path, metavar="PATH", help="compiler that produced the coverage report")
    parser.add_argument("--traces", type=Path, metavar="FILE",
                        help="write new Core allocation traces after the proofs pass")
    args = parser.parse_args()
    if args.coverage_only and args.traces:
        parser.error("--traces requires running the Lean proofs")
    report = args.coverage or args.coverage_only
    if bool(report) != bool(args.kamotsu):
        parser.error("supply --kamotsu with a coverage report")
    with tempfile.TemporaryDirectory(prefix="kvstore-decrease-") as tmp:
        work = Path(tmp)
        definitions = observe(work, args.release)
        if report is not None:
            compare_coverage(work, report, kamotsu=args.kamotsu, definitions=definitions)
        checked, inverted, weak = witnesses(definitions)
        checked += "\n" + statements(work, definitions, "StoreView.lean.inc", REFINEMENTS)
        checked += "\n" + statements(work, definitions, "StorePush.lean.inc", HISTORY)
        checked += "\n" + statements(work, definitions, "StoreLookup.lean.inc", LOOKUP)
        checked += "\n" + (HERE / "StoreChains.lean.inc").read_text(encoding="utf-8")
        checked += "\n" + statements(work, definitions, "StoreExamples.lean.inc", COLLECTION_EXAMPLES)
        checked += "\n" + statements(work, definitions, "StoreWrites.lean.inc", WRITES)
        checked += "\n" + statements(work, definitions, "StoreReturns.lean.inc", RETURNS)
        checked += "\n" + statements(work, definitions, "StoreLaws.lean.inc", UPDATE_LAWS)
        checked += "\n" + statements(work, definitions, "StoreResults.lean.inc", RESULTS)
        checked += "\n" + early_returns(work, definitions)
        checked += "\n" + remaining_store(work, definitions)
        if args.coverage_only is not None:
            print("Checked linked declarations and theorem statement identities. Lean proofs were skipped.")
            return
        env = lean_environment(work)
        opts = ["lean", "-DautoImplicit=false", "-Dlinter.unusedVariables=false",
                "-DmaxRecDepth=4096", "-DwarningAsError=true"]
        byte_reserve.check(work)
        wide_reserve.compare(work / "process.c")
        layout_cases.models(work, env)
        layout_cases.check(work, args.release, env)
        check_get(work, env)
        prove_module(work, "ReadReserve", "", (HERE / "ReadReserve.lean.inc").read_text(encoding="utf-8"), env)
        (work / "Descent.lean").write_text(checked)
        subprocess.run([*opts, "-o", "Descent.olean", "Descent.lean"], cwd=work, env=env, check=True)
        subprocess.run(["leanchecker", "Descent"], cwd=work, env=env, check=True)
        traces = demo_execution.check(work, env)
        prove_module(work, "ReadDisplay", "", (HERE / "ReadDisplay.lean.inc").read_text(encoding="utf-8"), env)
        for name, source in [("Inverted", inverted), ("Weak", weak)]:
            filename = f"{name}.lean"
            (work / filename).write_text(source)
            result = subprocess.run([*opts, filename], cwd=work, env=env, capture_output=True, text=True)
            line = source[:source.index("cases link : b0_n.f_rest")].count("\n") + 1
            if result.returncode != 1 or not re.search(rf"{name}\.lean:{line}:\d+: error: omega", result.stdout):
                raise RuntimeError(f"expected rejection of {name} at omega: {result.stdout}{result.stderr}")
        if args.traces:
            with args.traces.open("xb") as output:
                output.write(traces)
    print("Checked native admission of the three store folds, refusal of four source mutations, "
          "identical one-worker and twelve-worker emission, production replay descent, "
          "weak and inverse controls, the original termination goal and twelve history helper obligations, "
          "the emitted replay_one and rollback_insert/delete statements, restoration at every key, "
          "conditional origin preservation, incorrect saved values, both table search lemmas, "
          "both try_get_clone return sites, all 42 goals of nine collection examples, "
          "eight table update lemma conclusions, "
          "all 95 HashMap operation goals including the ten return goals, 49 map and sequence obligations "
          "from 21 helpers, and all 340 obligations of module kvstore, including "
          "all 23 undo obligations and all 71 goals of its 13 examples. "
          "Checked all 74 caller obligations in main, including 24 for undo.")


if __name__ == "__main__":
    main()
