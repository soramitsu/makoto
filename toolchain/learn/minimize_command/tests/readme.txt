@ case level json 0
{"component":"Makotoc","kind":"status","message":"front end checked calibration 0.1.0 (3 source files; Core sha256:b7bf2301d73b9f2fd517968aae151a4a68ca0cc1643a7d9f723261f2a2d3d75e)","schema":"makoto.kamotsu.message.v0"}
{"component":"Kamotsu","kind":"status","message":"native witnesses for calibration: 29 searches, 29 replays, 0 cache hits, 0 rejected candidates","schema":"makoto.kamotsu.message.v0"}
{"bytes_read":0,"bytes_written":0,"cache_hits":0,"kind":"witness-cache","package":"calibration","profile":"makoto-linear/4","rejected":0,"replays":29,"schema":"makoto.kamotsu.message.v0","searches":29}
{"component":"Makotoc","kind":"status","message":"proof replay accepted all 29 obligations (makoto-linear/4)","schema":"makoto.kamotsu.message.v0"}
{"kind":"learn","report":{"at_most":"0","best":{"index":null,"input":["245003304183075693693629717350873112248"],"value":"0"},"budget":16,"domain":{"kind":"box","max":["340282366920938463463374607431768211455"],"min":["0"]},"evaluations":4,"guide":null,"input_sources":"sha256:5f7a448f23d7cb283c695587a27791a84b4b09ab4718f83b6e1e031c9c489993","item":"calibration::level","model":{"family":"nearest-lines-v1","observations":[{"index":null,"input":["170141183460469231731687303715884105728"],"value":"74862120722606461961942413634989006520"},{"index":null,"input":["0"],"value":"245003304183075693693629717350873112248"},{"index":null,"input":["340282366920938463463374607431768211455"],"value":"95279062737862769769744890080895099207"},{"index":null,"input":["245003304183075693693629717350873112248"],"value":"0"}],"spans":["340282366920938463463374607431768211455"]},"output_type":"u128","resumed":null,"review_digest":"sha256:9db581ee45680cf607a29fd74077b0f507ba3a0252af37fcf2c458bfb87d833d","schema":"makoto.learn.minimize.v1","stop":"target","target_met":true,"teacher_model":"sha256:446ca67262913ce08aae613c206c54df887df681f1f6fdb6d05ea646d81454d5","teacher_steps":16,"unbounded_evidence":null},"schema":"makoto.kamotsu.message.v0"}
@ stderr
@ case alignment human 0
Best measured calibration::alignment output 0 at [-7301, 12803] after 15 evaluations (target).
Target of at most 100 met.
@ stderr
     Makotoc  front end checked calibration 0.1.0 (3 source files; Core sha256:b7bf2301d73b9f2fd517968aae151a4a68ca0cc1643a7d9f723261f2a2d3d75e)
     Kamotsu  native witnesses for calibration: 29 searches, 29 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 29 obligations (makoto-linear/4)
@ case alignment-bounds human 0
Best measured calibration::alignment output 301 at [-7000, 12803] after 4 evaluations (target).
Target of at most 301 met.
@ stderr
     Makotoc  front end checked calibration 0.1.0 (3 source files; Core sha256:b7bf2301d73b9f2fd517968aae151a4a68ca0cc1643a7d9f723261f2a2d3d75e)
     Kamotsu  native witnesses for calibration: 29 searches, 29 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 29 obligations (makoto-linear/4)
@ case distance human 0
Best measured cost::distance output 0 at [1606938044258990275541962092341162602522202993782792835301393] after 3 evaluations (target).
Target of at most 0 met.
@ stderr
     Makotoc  front end checked bigcost 0.1.0 (3 source files; Core sha256:cdb7833f1c783585e83b30c9710fd57593de66779ea40e6197bb5c7a51f20618)
     Kamotsu  native witnesses for bigcost: 18 searches, 18 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 18 obligations (makoto-linear/4)
@ case loss human 0
Best measured cost::loss output 340282366920938463463374607431768211463 at [-1606938044258990275541962092341162602522202993782792835301393] after 3 evaluations (target).
Target of at most 340282366920938463463374607431768211463 met.
@ stderr
     Makotoc  front end checked bigcost 0.1.0 (3 source files; Core sha256:cdb7833f1c783585e83b30c9710fd57593de66779ea40e6197bb5c7a51f20618)
     Kamotsu  native witnesses for bigcost: 18 searches, 18 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 18 obligations (makoto-linear/4)
@ case pixels human 0
Best measured meter::score output 10 at input row 1 [1, 0] after 3 evaluations (exhausted).
@ stderr
     Makotoc  front end checked photometry 0.1.0 (9 source files; Core sha256:0fbffb3b53cc3f1c25a405329bb0bd412256a9dddddfba0ab465f2aed083e0c9)
     Kamotsu  native witnesses for photometry: 108 searches, 108 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 108 obligations (makoto-linear/3)
@ case word human 0
Best measured codec::decode output 4660 at [52, 18] after 1 evaluation (exhausted).
@ stderr
     Makotoc  front end checked codec 0.1.0 (7 source files; Core sha256:cf2d7c6d95f0334413195cbc263fe16302907601093a459ea49ab981dffa5f14)
     Kamotsu  native witnesses for codec: 52 searches, 52 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 52 obligations (makoto-linear/3)
@ case word json 0
{"component":"Makotoc","kind":"status","message":"front end checked codec 0.1.0 (7 source files; Core sha256:cf2d7c6d95f0334413195cbc263fe16302907601093a459ea49ab981dffa5f14)","schema":"makoto.kamotsu.message.v0"}
{"component":"Kamotsu","kind":"status","message":"native witnesses for codec: 52 searches, 52 replays, 0 cache hits, 0 rejected candidates","schema":"makoto.kamotsu.message.v0"}
{"bytes_read":0,"bytes_written":0,"cache_hits":0,"kind":"witness-cache","package":"codec","profile":"makoto-linear/3","rejected":0,"replays":52,"schema":"makoto.kamotsu.message.v0","searches":52}
{"component":"Makotoc","kind":"status","message":"proof replay accepted all 52 obligations (makoto-linear/3)","schema":"makoto.kamotsu.message.v0"}
{"kind":"learn","report":{"at_most":null,"best":{"index":null,"input":["52","18"],"value":"4660"},"budget":64,"domain":{"kind":"box","max":["52","18"],"min":["52","18"]},"evaluations":1,"guide":null,"input_sources":"sha256:ee30528a94419bf43d0ad781ea09300fb5a16f9ef55174a74d628d28576567bd","item":"codec::decode","model":{"family":"nearest-lines-v1","observations":[{"index":null,"input":["52","18"],"value":"4660"}],"spans":["0","0"]},"output_type":"u16","resumed":null,"review_digest":"sha256:c2c8047ce0d438b93e4ccd16c86f49368dde56b15a0f06a552560f663c131133","schema":"makoto.learn.minimize.v1","stop":"exhausted","target_met":null,"teacher_model":"sha256:bea60e275e80fa5c5e9dd6f9ac5b2687f8af3da68bca8811e045e5d5acc8fd11","teacher_steps":9,"unbounded_evidence":null},"schema":"makoto.kamotsu.message.v0"}
@ stderr
@ case energy human 0
Best measured samples::energy output 2 at input row 1 after 3 evaluations (target).
Target of at most 2 met.
@ stderr
     Makotoc  front end checked shapes 0.1.0 (7 source files; Core sha256:a795531a7425bd72413b22b6e135bf250be73aa0784311604fba83f6cefad6ea)
     Kamotsu  native witnesses for shapes: 97 searches, 97 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 97 obligations (makoto-linear/3)
@ case drift json 0
{"component":"Makotoc","kind":"status","message":"front end checked histories 0.1.0 (5 source files; Core sha256:0a50b7a971695edf47f45342a2f96e34061a005d6a08cd8c67ca9d2d96eb395b)","schema":"makoto.kamotsu.message.v0"}
{"component":"Kamotsu","kind":"status","message":"native witnesses for histories: 41 searches, 41 replays, 0 cache hits, 0 rejected candidates","schema":"makoto.kamotsu.message.v0"}
{"bytes_read":0,"bytes_written":0,"cache_hits":0,"kind":"witness-cache","package":"histories","profile":"makoto-linear/4","rejected":0,"replays":41,"schema":"makoto.kamotsu.message.v0","searches":41}
{"component":"Makotoc","kind":"status","message":"proof replay accepted all 41 obligations (makoto-linear/4)","schema":"makoto.kamotsu.message.v0"}
{"kind":"learn","report":{"at_most":"-255","best":{"index":1,"input":null,"value":"-255"},"budget":64,"domain":{"digest":"sha256:23181a0736e1554ab57e5b3894f6b81992863e6a537a8edd1d78919a1f323213","feature_min":[0,-128,-128,-128,-128,0,-524288],"features":["length","first","last","min","max","nonzero","sum"],"kind":"sequence","rows":3},"evaluations":3,"guide":null,"input_sources":"sha256:cec026e94d918fcdc2eb1ab19d0e54955bcc222565bf2e43886408a085f04818","item":"window::drift","model":{"family":"nearest-pool-v1","observations":[{"features":["2","0","255","0","255","2","524287"],"index":0,"value":"255"},{"features":["2","128","128","128","128","0","524288"],"index":2,"value":"0"},{"features":["2","255","0","0","255","2","524287"],"index":1,"value":"-255"}],"spans":["0","255","255","128","127","2","1"]},"output_type":"i16","resumed":null,"review_digest":"sha256:3a21a37d0d3390b33adc31b80c0701c9a5853bbc0df6c35a819f8a23ffc9eafd","schema":"makoto.learn.minimize.v1","stop":"target","target_met":true,"teacher_model":"sha256:4459758fd669705ba113f74b9fdc2a814bd484331d7309f318767ea48d717271","teacher_steps":39,"unbounded_evidence":null},"schema":"makoto.kamotsu.message.v0"}
@ stderr
@ case drift human 0
Best measured window::drift output -255 at input row 1 after 3 evaluations (target).
Target of at most -255 met.
@ stderr
     Makotoc  front end checked histories 0.1.0 (5 source files; Core sha256:0a50b7a971695edf47f45342a2f96e34061a005d6a08cd8c67ca9d2d96eb395b)
     Kamotsu  native witnesses for histories: 41 searches, 41 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 41 obligations (makoto-linear/4)
@ case history json 0
{"component":"Makotoc","kind":"status","message":"front end checked histories 0.1.0 (5 source files; Core sha256:0a50b7a971695edf47f45342a2f96e34061a005d6a08cd8c67ca9d2d96eb395b)","schema":"makoto.kamotsu.message.v0"}
{"component":"Kamotsu","kind":"status","message":"native witnesses for histories: 41 searches, 41 replays, 0 cache hits, 0 rejected candidates","schema":"makoto.kamotsu.message.v0"}
{"bytes_read":0,"bytes_written":0,"cache_hits":0,"kind":"witness-cache","package":"histories","profile":"makoto-linear/4","rejected":0,"replays":41,"schema":"makoto.kamotsu.message.v0","searches":41}
{"component":"Makotoc","kind":"status","message":"proof replay accepted all 41 obligations (makoto-linear/4)","schema":"makoto.kamotsu.message.v0"}
{"kind":"learn","report":{"at_most":null,"best":{"index":1,"input":null,"value":"6"},"budget":64,"domain":{"digest":"sha256:da2ff50210176939cabe3a26ee72414000778e07d3dd4ce64f013b9937d3e227","feature_min":[0,0,0,0,0],"features":["root.value","root.tail?","root.tail.value","root.tail.tail?","root.tail.tail.value"],"kind":"recursive","rows":3},"evaluations":3,"guide":null,"input_sources":"sha256:cec026e94d918fcdc2eb1ab19d0e54955bcc222565bf2e43886408a085f04818","item":"history::score","model":{"family":"nearest-pool-v1","observations":[{"features":["9","1","4","0","0"],"index":0,"value":"22"},{"features":["8","1","0","1","255"],"index":2,"value":"16"},{"features":["3","0","0","0","0"],"index":1,"value":"6"}],"spans":["6","1","4","1","255"]},"output_type":"u16","resumed":null,"review_digest":"sha256:3a21a37d0d3390b33adc31b80c0701c9a5853bbc0df6c35a819f8a23ffc9eafd","schema":"makoto.learn.minimize.v1","stop":"exhausted","target_met":null,"teacher_model":"sha256:11ed182b61fff5093a67654ea535cda4b481c7deaa45a26a0423453079408f56","teacher_steps":31,"unbounded_evidence":null},"schema":"makoto.kamotsu.message.v0"}
@ stderr
@ case history human 0
Best measured history::score output 6 at input row 1 after 3 evaluations (exhausted).
@ stderr
     Makotoc  front end checked histories 0.1.0 (5 source files; Core sha256:0a50b7a971695edf47f45342a2f96e34061a005d6a08cd8c67ca9d2d96eb395b)
     Kamotsu  native witnesses for histories: 41 searches, 41 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 41 obligations (makoto-linear/4)
@ case influence human 0
Best measured network::influence output 14 at input row 1 after 2 evaluations (target).
Target of at most 14 met.
@ stderr
     Makotoc  front end checked shapes 0.1.0 (7 source files; Core sha256:a795531a7425bd72413b22b6e135bf250be73aa0784311604fba83f6cefad6ea)
     Kamotsu  native witnesses for shapes: 97 searches, 97 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 97 obligations (makoto-linear/3)
@ case estimate human 0
Best measured calibration::alignment output 4 at [-7300, 12800] after 2 evaluations (target).
Evaluated the guide estimate::alignment 1024 times. Inputs it proposed: 1, of which improved the result: 1.
Target of at most 4 met.
@ stderr
     Makotoc  front end checked calibration 0.1.0 (5 source files; Core sha256:eb8cfcba9a64be8107a60a53c1f6cd9c689f482415c7280ff3c41e76a46cfa1a)
     Kamotsu  native witnesses for calibration: 62 searches, 62 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 62 obligations (makoto-linear/4)
@ case estimate json 0
{"component":"Makotoc","kind":"status","message":"front end checked calibration 0.1.0 (5 source files; Core sha256:eb8cfcba9a64be8107a60a53c1f6cd9c689f482415c7280ff3c41e76a46cfa1a)","schema":"makoto.kamotsu.message.v0"}
{"component":"Kamotsu","kind":"status","message":"native witnesses for calibration: 62 searches, 62 replays, 0 cache hits, 0 rejected candidates","schema":"makoto.kamotsu.message.v0"}
{"bytes_read":0,"bytes_written":0,"cache_hits":0,"kind":"witness-cache","package":"calibration","profile":"makoto-linear/4","rejected":0,"replays":62,"schema":"makoto.kamotsu.message.v0","searches":62}
{"component":"Makotoc","kind":"status","message":"proof replay accepted all 62 obligations (makoto-linear/4)","schema":"makoto.kamotsu.message.v0"}
{"kind":"learn","report":{"at_most":"4","best":{"index":null,"input":["-7300","12800"],"value":"4"},"budget":2,"domain":{"kind":"box","max":["32767","32767"],"min":["-32768","-32768"]},"evaluations":2,"guide":{"evaluations":1024,"improvements":1,"item":"estimate::alignment","minimizer":["-7300","12800"],"proposals":1,"steps":14336},"input_sources":"sha256:e80b59acc7ca01b991f49b2da15c54b671f592c6adb50bbd87f212ba57da30f8","item":"calibration::alignment","model":{"family":"big-models-v2","observations":[{"index":null,"input":["0","0"],"value":"20104"},{"index":null,"input":["-7300","12800"],"value":"4"}],"spans":["65535","65535"]},"output_type":"i32","resumed":null,"review_digest":"sha256:fa528786ca17896ecdb46e1cdc73c511e53cdc09ff19794ee90977476a4f6458","schema":"makoto.learn.minimize.v1","stop":"target","target_met":true,"teacher_model":"sha256:adaecfad33e0e114c0c95dfe1e8e5c52dc8b7556427caac28ff85f7ad1d64709","teacher_steps":28,"unbounded_evidence":null},"schema":"makoto.kamotsu.message.v0"}
@ stderr
@ case split human 0
Best measured calibration::level output 0 at [245003304183075693693629717350873112248] after 3 evaluations (type-minimum).
@ stderr
     Makotoc  front end checked calibration 0.1.0 (3 source files; Core sha256:b7bf2301d73b9f2fd517968aae151a4a68ca0cc1643a7d9f723261f2a2d3d75e)
     Kamotsu  native witnesses for calibration: 29 searches, 29 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 29 obligations (makoto-linear/4)
@ file run.json -rw-r--r--
{
"schema": "makoto.learn.observations.v1",
"item": "calibration::level",
"teacher_model": "sha256:446ca67262913ce08aae613c206c54df887df681f1f6fdb6d05ea646d81454d5",
"input_types": ["u128"],
"output_type": "u128",
"guide": null,
"domain": {"kind":"box","max":["340282366920938463463374607431768211455"],"min":["0"]},
"observations": [
{"input":["170141183460469231731687303715884105728"],"value":"74862120722606461961942413634989006520"},
{"input":["170141183460469231731687303715884105727"],"value":"74862120722606461961942413634989006521"},
{"input":["245003304183075693693629717350873112248"],"value":"0"}
],
"outside_domain": [
]
}

@ case split-rest human 0
Best measured calibration::level output 0 at [245003304183075693693629717350873112248] after 0 new evaluations and 3 saved (type-minimum).
The best saved input was measured again and gave the same output.
@ stderr
     Makotoc  front end checked calibration 0.1.0 (3 source files; Core sha256:b7bf2301d73b9f2fd517968aae151a4a68ca0cc1643a7d9f723261f2a2d3d75e)
     Kamotsu  native witnesses for calibration: 29 searches, 29 replays, 0 cache hits, 0 rejected candidates
     Makotoc  proof replay accepted all 29 obligations (makoto-linear/4)
@ file run.json -rw-r--r--
{
"schema": "makoto.learn.observations.v1",
"item": "calibration::level",
"teacher_model": "sha256:446ca67262913ce08aae613c206c54df887df681f1f6fdb6d05ea646d81454d5",
"input_types": ["u128"],
"output_type": "u128",
"guide": null,
"domain": {"kind":"box","max":["340282366920938463463374607431768211455"],"min":["0"]},
"observations": [
{"input":["170141183460469231731687303715884105728"],"value":"74862120722606461961942413634989006520"},
{"input":["170141183460469231731687303715884105727"],"value":"74862120722606461961942413634989006521"},
{"input":["245003304183075693693629717350873112248"],"value":"0"}
],
"outside_domain": [
]
}

