"""Compose compiled literal operations and closed frame fixtures with proved native callees."""
from frame_closed import run as closed_fixtures
from literal_cache import run as cached_formatter
from literal_io import run as literal_ops
from macho import require


def add(image,core,work,results):
    names={r["name"] for group in results.values() for r in group}
    prerequisites={"literal::prefix_crc","simdutf8::valid_utf8","frame::inspect_header","frame::write_frame",
                   "frame::write_header","frame::write_word","frame::crc64_xz"}
    require(prerequisites<=names,"missing literal/frame native proof: "+str(prerequisites-names))
    results["frame-closed"]=closed_fixtures(image,core,work/"frame-closed")
    results["literal-io"]=literal_ops(image,core,work/"literal-io")
    helper=cached_formatter(image,core,work/"literal-cache")
    formatter=next(r for r in results["literal-io"] if r["name"]=="literal::format")
    formatter.update({"cache_helper_total":True,"cache_helper":helper})
