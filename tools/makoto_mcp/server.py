"""Local stdio MCP server for the Makoto compiler and release verifier."""

import argparse
import asyncio
import json
from pathlib import Path

from mcp.server import Server
from mcp.server.stdio import stdio_server
from mcp.types import CallToolRequestParams, CallToolResult, ListToolsResult, TextContent, Tool
from pydantic import BaseModel, ConfigDict, Field

from toolchain import REVIEW_DIGEST, Toolchain


class PackageArgs(BaseModel):
    # In particular a misspelled verifier policy must not silently select the default.
    model_config = ConfigDict(extra="forbid", strict=True)
    package: str = Field(default=".", description="Package directory relative to the configured workspace.")


class ExplainArgs(PackageArgs):
    obligation_id: str = Field(description="Goal ID returned by list_obligations.")


class PinnedPackageArgs(PackageArgs):
    expected_review: str | None = Field(
        default=None, pattern=REVIEW_DIGEST, description="Previously approved sha256 digest from review."
    )


class CompatArgs(PackageArgs):
    baseline: str = Field(description="Previous package directory relative to the workspace. The candidate is package.")


class VerifyArgs(PinnedPackageArgs):
    ofuda: str = Field(description="Release certificate path relative to the package.")
    artifact: str = Field(description="Release artifact path relative to the package.")
    policy: str | None = Field(default=None, description="Trusted verifier policy file relative to the package. Required for approval.")
    reviews: str | None = Field(default=None, description="Directory of detached review signatures relative to the package.")


class CommandOutput(BaseModel):
    exit_code: int
    records: list[dict]
    stderr: str


TOOLS = {
    "check": (PinnedPackageArgs, "Check a package and replay its required source proofs."),
    "review": (PackageArgs, "Inspect the sealed specification and digest. This does not approve the specification."),
    "compat": (
        CompatArgs,
        "Compare baseline to package. Inspect the verdict, changed interfaces and any counterexample. "
        "Comparison certificates are temporary.",
    ),
    "list_obligations": (PackageArgs, "List regenerated obligations in goal order, with IDs, claims and locations."),
    "explain": (ExplainArgs, "Show a goal, its premises and the proof status recorded in the package lock."),
    "proof_coverage": (
        PackageArgs, "Measure native replay and report open goals and definitions without updating the lock."
    ),
    "verify": (
        VerifyArgs,
        "Independently verify a release with trusted signatures. Supply policy and reviews for acceptance. "
        "Exit 4 means source-proof replay passed and native artifact checks are pending.",
    ),
}


async def serve(toolchain: Toolchain) -> None:
    tools = [
        Tool(
            name=name,
            description=description,
            input_schema=args.model_json_schema(),
            output_schema=CommandOutput.model_json_schema(),
        )
        for name, (args, description) in TOOLS.items()
    ]

    async def list_tools(_ctx, _params) -> ListToolsResult:
        return ListToolsResult(tools=tools)

    async def call_tool(_ctx, params: CallToolRequestParams) -> CallToolResult:
        try:
            if params.name not in TOOLS:
                raise ValueError(f"Unknown Makoto tool: {params.name}")
            model, _ = TOOLS[params.name]
            args = model.model_validate(params.arguments or {})
            output = await toolchain.run(params.name, **args.model_dump())
        except (ValueError, OSError) as error:
            return CallToolResult(content=[TextContent(type="text", text=str(error))], is_error=True)
        return CallToolResult(
            content=[TextContent(type="text", text=json.dumps(output, ensure_ascii=False))],
            structured_content=output,
            is_error=output["exit_code"] != 0,
        )

    server = Server("Makoto", on_list_tools=list_tools, on_call_tool=call_tool)
    async with stdio_server() as (reader, writer):
        await server.run(reader, writer, server.create_initialization_options())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", required=True, type=Path, help="workspace containing the Makoto packages")
    parser.add_argument("--bin-dir", required=True, type=Path, help="directory containing kamotsu and makotoc")
    args = parser.parse_args()
    try:
        toolchain = Toolchain(args.workspace, args.bin_dir)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    asyncio.run(serve(toolchain))


if __name__ == "__main__":
    main()
