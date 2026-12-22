// Persist one device-compiled kernel, then require an archive hit on reload.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cstdio>

static int fail(const char *where, NSError *error) {
    fprintf(stderr, "%s: %s\n", where, error ? error.localizedDescription.UTF8String : "unavailable");
    return 1;
}

int main(int argc, char **argv) {
    @autoreleasepool {
        if (argc != 4) {
            fprintf(stderr, "usage: archive input.metallib entry output.metallib\n");
            return 2;
        }
        id<MTLDevice> device = MTLCreateSystemDefaultDevice();
        if (!device) return fail("Metal", nil);
        NSError *error = nil;
        NSURL *input = [NSURL fileURLWithPath:@(argv[1])];
        NSURL *output = [NSURL fileURLWithPath:@(argv[3])];
        if ([NSFileManager.defaultManager fileExistsAtPath:output.path])
            return fail("output must be a fresh path", nil);
        id<MTLLibrary> lib = [device newLibraryWithURL:input error:&error];
        if (!lib) return fail("load library", error);
        id<MTLFunction> fn = [lib newFunctionWithName:@(argv[2])];
        if (!fn || fn.functionType != MTLFunctionTypeKernel) return fail("compute entry", nil);
        auto spec = [MTLComputePipelineDescriptor new];
        spec.computeFunction = fn;
        auto desc = [MTLBinaryArchiveDescriptor new];
        auto binary = [device newBinaryArchiveWithDescriptor:desc error:&error];
        if (!binary || ![binary addComputePipelineFunctionsWithDescriptor:spec error:&error])
            return fail("compile", error);
        if (![binary serializeToURL:output error:&error]) return fail("serialize", error);
        desc.url = output;
        auto stored = [device newBinaryArchiveWithDescriptor:desc error:&error];
        if (!stored) return fail("reload", error);
        spec.binaryArchives = @[stored];
        auto state = [device newComputePipelineStateWithDescriptor:spec
            options:MTLPipelineOptionFailOnBinaryArchiveMiss reflection:nil error:&error];
        if (!state) return fail("archive lookup", error);
        auto info = @{@"registry_id": @(device.registryID).stringValue, @"entry": fn.name,
                      @"simd_width": @(state.threadExecutionWidth),
                      @"max_threads": @(state.maxTotalThreadsPerThreadgroup),
                      @"threadgroup_bytes": @(state.staticThreadgroupMemoryLength)};
        auto json = [NSJSONSerialization dataWithJSONObject:info options:0 error:&error];
        if (!json || fwrite(json.bytes,1,json.length,stdout) != json.length) return fail("JSON", error);
        putchar('\n');
    }
    return 0;
}
