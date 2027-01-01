// An HTTPS server from Node's own `https` module, on 127.0.0.1 with TLS 1.3. It
// is a peer that shares no code with Makoto.
//
//   node node_server.js CERT KEY
//
// It describes each request in JSON. Paths under /chunked get 50 chunks of 1000
// letters. The first line of the output is `port N`.
'use strict';
const https = require('https');
const fs = require('fs');
const [cert, key] = process.argv.slice(2);
const s = https.createServer({cert: fs.readFileSync(cert), key: fs.readFileSync(key), minVersion: 'TLSv1.3'}, (req, res) => {
  const parts = [];
  req.on('data', d => parts.push(d));
  req.on('end', () => {
    const body = Buffer.concat(parts);
    if (req.url.startsWith('/chunked')) {
      res.writeHead(200, {'content-type': 'text/plain'});
      for (let i = 0; i < 50; i++) res.write('x'.repeat(1000));
      res.end();
      return;
    }
    const out = Buffer.from(JSON.stringify({method: req.method, len: body.length, auth: req.headers['authorization'] || null}));
    res.writeHead(200, {'content-type': 'application/json', 'content-length': out.length});
    res.end(out);
  });
});
s.listen(0, '127.0.0.1', () => { console.log('port ' + s.address().port); });
