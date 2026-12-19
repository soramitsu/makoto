// clang++ -std=c++17 -O3 -fobjc-arc runner.mm -framework Foundation -framework Metal -o runner
//
// Each successful invocation prints one JSON object. Errors go to stderr.
//   runner --device
//       Hardware limits, Apple GPU family number (0 for other devices) and
//       SIMD width of a tiny compiled probe. No work is dispatched.
//   runner --pipeline LIB.metallib FUNCTION
//       Actual pipeline limits. threadgroup_bytes is STATIC usage here and
//       in map mode, whereas --device reports the available device capacity.
//   runner LIB.metallib WIDTH ITEMS REPS INPUT.bin OUTPUT.bin [ITEMS_PER_THREAD [INPUT_WORDS_PER_ITEM]]
//       mk_map takes item-major uint32 input at buffer 0, one uint32 output
//       per item at buffer 1 and uint32 item count at buffer 2. The caller
//       specifies the generated kernel's coarsening factor (1, 2 or 4,
//       default 1) and, optionally, the exact number of words in one record.
//       gpu_ns contains one GPU command duration per measured repetition.
//       All host I/O, pipeline creation, checks and warmups are excluded.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>

namespace {
using Device = id<MTLDevice>;
using Pipeline = id<MTLComputePipelineState>;

[[noreturn]] void fail(const char *what, NSError *error = nil) {
    const char *detail = error.localizedDescription.UTF8String;
    throw std::runtime_error(detail ? std::string(what) + ": " + detail : what);
}

uint32_t positive(const char *str, const char *name) {
    const char *end = str + std::strlen(str);
    uint32_t value = 0;
    const auto parsed = std::from_chars(str, end, value);
    if (parsed.ec != std::errc{} || parsed.ptr != end || value == 0)
        throw std::runtime_error(std::string("expected positive uint32 for ") + name);
    return value;
}

NSString *text(const char *arg) {
    NSString *s = [NSString stringWithUTF8String:arg];
    if (!s.length) fail("expected a nonempty UTF-8 argument");
    return s;
}

NSURL *file(const char *path) {
    return [NSURL fileURLWithPath:text(path) isDirectory:NO];
}

Pipeline compile(Device device, id<MTLLibrary> library, NSString *name) {
    auto fn = [library newFunctionWithName:name];
    if (!fn || fn.functionType != MTLFunctionTypeKernel)
        fail("compute kernel not found");
    NSError *error = nil;
    auto state = [device newComputePipelineStateWithFunction:fn error:&error];
    if (!state) fail("cannot create compute pipeline", error);
    if (!state.threadExecutionWidth || !state.maxTotalThreadsPerThreadgroup ||
        state.staticThreadgroupMemoryLength > device.maxThreadgroupMemoryLength)
        fail("unusable pipeline resource limits");
    return state;
}

Pipeline load(Device device, NSURL *url, NSString *name) {
    NSError *error = nil;
    auto library = [device newLibraryWithURL:url error:&error];
    if (!library) fail("cannot load Metal library", error);
    return compile(device, library, name);
}

NSDictionary *deviceInfo(Device device) {
    NSString *source = @"#include <metal_stdlib>\nusing namespace metal;\n"
                        "kernel void mk_probe(device uint *v [[buffer(0)]], "
                        "uint i [[thread_position_in_grid]]) { v[i] = i; }";
    NSError *error = nil;
    auto library = [device newLibraryWithSource:source options:nil error:&error];
    if (!library) fail("cannot compile SIMD probe", error);
    Pipeline probe = compile(device, library, @"mk_probe");
    // SDK family values MTLGPUFamilyApple1 ... Apple11 are consecutive.
    unsigned family = 11;
    while (family && ![device supportsFamily:static_cast<MTLGPUFamily>(MTLGPUFamilyApple1 + family - 1)])
        --family;
    return @{@"name":device.name, @"registry_id":@(device.registryID).stringValue,
             @"os":NSProcessInfo.processInfo.operatingSystemVersionString,
             @"family":@(family), @"simd_width":@(probe.threadExecutionWidth),
             @"max_threads":@(device.maxThreadsPerThreadgroup.width),
             @"threadgroup_bytes":@(device.maxThreadgroupMemoryLength),
             @"max_buffer_bytes":@(device.maxBufferLength)};
}

NSDictionary *limits(Pipeline state) {
    return @{@"simd_width":@(state.threadExecutionWidth),
             @"max_threads":@(state.maxTotalThreadsPerThreadgroup),
             @"threadgroup_bytes":@(state.staticThreadgroupMemoryLength),
             @"registry_id":@(state.device.registryID).stringValue};
}

uint64_t dispatch(id<MTLCommandQueue> queue, Pipeline state, id<MTLBuffer> input,
                  id<MTLBuffer> output, uint32_t width, uint32_t items, uint32_t factor) {
    @autoreleasepool {
        auto command = [queue commandBuffer];
        auto encoder = [command computeCommandEncoder];
        if (!encoder) fail("cannot encode command");
        [encoder setComputePipelineState:state];
        [encoder setBuffer:input offset:0 atIndex:0];
        [encoder setBuffer:output offset:0 atIndex:1];
        [encoder setBytes:&items length:sizeof(items) atIndex:2];
        const NSUInteger threads = 1 + (items - 1) / factor;
        [encoder dispatchThreads:MTLSizeMake(threads, 1, 1)
           threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
        [encoder endEncoding];
        [command commit];
        [command waitUntilCompleted];
        if (command.status != MTLCommandBufferStatusCompleted)
            fail("GPU command failed", command.error);
        const double ns = (command.GPUEndTime - command.GPUStartTime) * 1e9;
        if (!(command.GPUStartTime > 0 && std::isfinite(ns) && ns >= 0.5))
            fail("GPU timing unavailable");
        return static_cast<uint64_t>(std::llround(ns));
    }
}

NSDictionary *benchmark(Device device, int argc, char **argv) {
    const auto width = positive(argv[2], "WIDTH");
    const auto items = positive(argv[3], "ITEMS");
    const auto reps = positive(argv[4], "REPS");
    const auto factor = argc > 7 ? positive(argv[7], "ITEMS_PER_THREAD") : 1u;
    const auto words = argc > 8 ? positive(argv[8], "INPUT_WORDS_PER_ITEM") : 0u;
    if (factor != 1 && factor != 2 && factor != 4)
        fail("ITEMS_PER_THREAD must be 1, 2 or 4");
    NSURL *lib = file(argv[1]), *src = file(argv[5]), *dest = file(argv[6]);
    if ([dest.URLByResolvingSymlinksInPath isEqual:src.URLByResolvingSymlinksInPath] ||
        [dest.URLByResolvingSymlinksInPath isEqual:lib.URLByResolvingSymlinksInPath])
        fail("output must be distinct from input and library");

    Pipeline state = load(device, lib, @"mk_map");
    if (width > state.maxTotalThreadsPerThreadgroup || width > device.maxThreadsPerThreadgroup.width)
        fail("WIDTH exceeds pipeline or hardware limit");
    NSError *error = nil;
    NSData *bytes = [NSData dataWithContentsOfURL:src options:NSDataReadingMappedIfSafe error:&error];
    if (!bytes) fail("cannot read input", error);
    const NSUInteger outputBytes = sizeof(uint32_t) * static_cast<NSUInteger>(items);
    if (!bytes.length || bytes.length % outputBytes)
        fail("input must contain ITEMS equal-size nonempty uint32 records");
    if (words && bytes.length / outputBytes != words)
        fail("input length does not match INPUT_WORDS_PER_ITEM");
    if (bytes.length > device.maxBufferLength || bytes.length / sizeof(uint32_t) > UINT32_MAX)
        fail("input exceeds buffer or index capacity");
    auto input = [device newBufferWithBytes:bytes.bytes length:bytes.length options:MTLResourceStorageModeShared];
    auto output = [device newBufferWithLength:outputBytes options:MTLResourceStorageModeShared];
    auto queue = [device newCommandQueue];
    if (!input || !output.contents || !queue) fail("cannot allocate Metal resources");

    NSMutableArray *times = [NSMutableArray array];
    NSData *reference = nil;
    constexpr unsigned warmups = 2;
    for (uint64_t i = 0; i < uint64_t(reps) + warmups; ++i) {
        // Complementary poison reveals slots never written by the kernel.
        std::memset(output.contents, i % 2 ? 0xA5 : 0x5A, outputBytes);
        const uint64_t ns = dispatch(queue, state, input, output, width, items, factor);
        if (!reference) reference = [NSData dataWithBytes:output.contents length:outputBytes];
        else if (std::memcmp(reference.bytes, output.contents, outputBytes) != 0)
            fail("inconsistent or incomplete kernel output");
        if (i >= warmups) [times addObject:@(ns)];
    }
    if (![reference writeToURL:dest options:NSDataWritingAtomic error:&error])
        fail("cannot write output", error);
    NSMutableDictionary *result = [limits(state) mutableCopy];
    result[@"gpu_ns"] = times;
    result[@"width"] = @(width);
    result[@"items"] = @(items);
    result[@"warmups"] = @(warmups);
    result[@"items_per_thread"] = @(factor);
    result[@"input_words"] = @(bytes.length / outputBytes);
    return result;
}

NSDictionary *run(int argc, char **argv) {
    const bool probe = argc == 2 && std::strcmp(argv[1], "--device") == 0;
    const bool inspect = argc == 4 && std::strcmp(argv[1], "--pipeline") == 0;
    if (!probe && !inspect && (argc < 7 || argc > 9))
        fail("usage: runner --device | --pipeline LIB FUNCTION | LIB WIDTH ITEMS REPS INPUT OUTPUT [ITEMS_PER_THREAD [INPUT_WORDS_PER_ITEM]]");
    Device device = MTLCreateSystemDefaultDevice();
    if (!device) fail("no default Metal device available");
    if (probe) return deviceInfo(device);
    if (inspect) return limits(load(device, file(argv[2]), text(argv[3])));
    return benchmark(device, argc, argv);
}
} // namespace

int main(int argc, char **argv) {
    @autoreleasepool {
        @try {
            try {
                NSError *error = nil;
                NSData *json = [NSJSONSerialization dataWithJSONObject:run(argc, argv)
                                                               options:0 error:&error];
                if (!json) fail("cannot serialize Metal results", error);
                if (std::fwrite(json.bytes, 1, json.length, stdout) != json.length ||
                    std::putchar('\n') == EOF || std::fflush(stdout))
                    fail("cannot write Metal results");
                return 0;
            } catch (const std::exception &error) {
                std::fprintf(stderr, "metal runner: %s\n", error.what());
            }
        } @catch (NSException *error) {
            std::fprintf(stderr, "metal runner: %s\n", error.reason.UTF8String);
        }
        return 1;
    }
}

