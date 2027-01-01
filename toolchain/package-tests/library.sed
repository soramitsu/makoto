# With sed -E. The transcripts are from revision 48cecfbf. Since then the
# library has grown:
#   std::bytes  is new.
#   std::env    has Snapshot::value and its examples, and imports std::bytes.
#   std::net    has TcpStream::send, send_all and shutdown_write.
# A program that imports std::env or std::net has their goals and examples too.
# The parts that do so call `grown`. This script leaves out of their text only
# what the size of the library decides. An open goal, a status and a refusal
# stay as they are.

# The new functions of all three have goals and examples of their own.
/^!  *Saniwa  accepted (bytes|env|net)::/d
/^  example [a-z]* (bytes|env|net)::/d
# How many there are, in reports, in messages and in refusals.
s/"(replays|searches|obligations)":[0-9]+/"\1":N/g
s/^(  obligations: )[0-9]+ proved/\1N proved/
s/( release refused: [0-9]+ of )[0-9]+ obligations/\1N obligations/
s/ generated [0-9]+ obligations/ generated N obligations/
s/ evidence for [0-9]+ goals/ evidence for N goals/
s/: [0-9]+ searches, [0-9]+ replays,/: N searches, N replays,/
s/ accepted evidence for all [0-9]+ goals/ accepted evidence for all N goals/
s/ the evidence bundle \([0-9]+ objects\)/ the evidence bundle (N objects)/
# The files and functions of the whole program. std::bytes is one file more,
# and the text of std::env and std::net enters the digests.
s/"core":"sha256:[0-9a-f]*","examples":[0-9]*,"functions":[0-9]*,"kind":"check","lemmas":[0-9]*/"core":"sha256:CORE","examples":N,"functions":N,"kind":"check","lemmas":N/
/"kind":"check"/s/"(review_digest|sources)":"sha256:[0-9a-f]*"/"\1":"sha256:LIBRARY"/g
s/\([0-9]+ source files; Core sha256:[0-9a-f]*\)/(N source files; Core sha256:CORE)/
# The new functions of std::env and std::net moved the lines below them.
s/ at src\/(bytes|env|net)\.mkt:[0-9]+:/ at src\/\1.mkt:L:/
