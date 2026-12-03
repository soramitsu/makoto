// Extract glyph outlines as SVG path data with CoreText.
// usage: swift glyphs.swift <font.otf> <text> [unitsPerEm]
import Foundation
import CoreText
import CoreGraphics

let args = CommandLine.arguments
let url = URL(fileURLWithPath: args[1]) as CFURL
let text = args[2]
let size: CGFloat = args.count > 3 ? CGFloat(Double(args[3])!) : 1000

guard let descs = CTFontManagerCreateFontDescriptorsFromURL(url) as? [CTFontDescriptor], let desc = descs.first else {
    fatalError("cannot load font")
}
let font = CTFontCreateWithFontDescriptor(desc, size, nil)
let ascent = CTFontGetAscent(font)
let descent = CTFontGetDescent(font)

func f(_ v: CGFloat) -> String { String(format: "%.1f", v).replacingOccurrences(of: ".0", with: "") }

var out: [[String: Any]] = []
var penX: CGFloat = 0
for ch in text {
    let utf16 = Array(String(ch).utf16)
    var glyphs = [CGGlyph](repeating: 0, count: utf16.count)
    guard CTFontGetGlyphsForCharacters(font, utf16, &glyphs, utf16.count) else { fatalError("no glyph for \(ch)") }
    let g = glyphs[0]
    var adv = CGSize.zero
    CTFontGetAdvancesForGlyphs(font, .horizontal, [g], &adv, 1)
    let bbox = CTFontGetBoundingRectsForGlyphs(font, .horizontal, [g], nil, 1)
    var d = ""
    if let path = CTFontCreatePathForGlyph(font, g, nil) {
        // flip y: SVG y = ascent - y
        let ox = penX
        path.applyWithBlock { el in
            let e = el.pointee
            let p = e.points
            func pt(_ i: Int) -> String { "\(f(p[i].x + ox)) \(f(ascent - p[i].y))" }
            switch e.type {
            case .moveToPoint: d += "M\(pt(0))"
            case .addLineToPoint: d += "L\(pt(0))"
            case .addQuadCurveToPoint: d += "Q\(pt(0)) \(pt(1))"
            case .addCurveToPoint: d += "C\(pt(0)) \(pt(1)) \(pt(2))"
            case .closeSubpath: d += "Z"
            @unknown default: break
            }
        }
    }
    out.append([
        "char": String(ch), "advance": Double(adv.width), "x": Double(penX),
        "bbox": [Double(bbox.minX + penX), Double(ascent - bbox.maxY), Double(bbox.width), Double(bbox.height)],
        "d": d,
    ])
    penX += adv.width
}
let result: [String: Any] = ["ascent": Double(ascent), "descent": Double(descent), "size": Double(size), "width": Double(penX), "glyphs": out]
let data = try! JSONSerialization.data(withJSONObject: result, options: [.sortedKeys])
print(String(data: data, encoding: .utf8)!)
