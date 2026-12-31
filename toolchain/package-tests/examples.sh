# What the seven acceptance packages of kotowari/06-bootstrap.md need neither
# Lean nor a C compiler for, and three of their rejection cases.
. "$here/lib.sh"
. "$here/lib-example.sh"
for name in codec divrem fill ledger mask search transfer; do
    note "$name"
    example $name
    portable $name
done

note 'An example says what a contract admits, and the test what the function did'
example search observed
cat >> observed/src/search.spec.mkt <<'END'

example binary_search([2, 2, 2], 2) admits Some(0);
example binary_search([2, 2, 2], 2) forbids Some(3);
END
json --package observed test
grep '"kind":"example"' "$log/$step.out" | record 'the examples'
said | grep 'Stated ' | record 'the message about the first of the two'
brief

note 'A credit of one unit too many'
example ledger credit
once credit/src/ledger.mkt '    ledger[to] += amount;
' '    ledger[to] += amount + 1;
'
json --package credit test
brief

note 'One balance as both arguments'
example transfer twice
once twice/src/main.mkt 'let ok = transfer(&mut a, &mut b, 30);' 'let ok = transfer(&mut a, &mut a, 30);'
json --package twice check
brief
json --package twice build --release --unreviewed
brief
unpublished twice
