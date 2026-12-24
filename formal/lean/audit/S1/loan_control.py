"""Qualify total structured control and the continuation machine on the merged Core."""
import loan_counter_loop as loop

MODULES = ["LoanControl"+suffix for suffix in
           ("","Total","Stack","Simulation","Core","Count")]
MACHINE = "Makoto.S1.Control."
STRUCTURED = loop.machine.PREFIX+"Combined.Structured."
TARGETS = [MACHINE+k for k in ("seq_total","loop_total","sound","Path.progress",
                               "simulation","stack_sound")]
TARGETS += [STRUCTURED+k for k in ("actual","total","checked","released","prefix_safe")]
MAIN = "LoanControlDifferential.lean"
PIN = "fb94ca8e9506ef277ead932c91288fe7dcb3f3787da540f1140e4626c794961b"


def inputs(bundle, combined):
    prior, direct, _, _ = loop.inputs(bundle,combined)
    sources = {n:(loop.HERE/(n+".lean")).read_text() for n in MODULES}
    audit = loop.machine.scalar.verified.theorem_audit(MODULES,TARGETS,[MODULES[-1]])
    return {**prior,**direct},sources,audit,(loop.HERE/MAIN).read_text()


if __name__ == "__main__":
    loop.qualify(inputs, MAIN, PIN, __doc__)
