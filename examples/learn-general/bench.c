// Appended to makotoc's C source. Clang can inline both functions under
// identical conditions. Pixel is this library's only record (mk_s0).
#define BATCH(name, type, expression) \
void name(const uint8_t *a, const uint8_t *b, type *out, size_t count) { \
    for (size_t i = 0; i < count; ++i) out[i] = (expression); \
}

BATCH(reference_exposure, uint8_t, makoto_10photometry_8exposure_band(a[i]))
BATCH(fitted_exposure, uint8_t, makoto_10photometry_8exposure_preview(a[i]))
BATCH(reference_contrast, uint8_t, makoto_10photometry_8contrast_distance(a[i], b[i]))
BATCH(fitted_contrast, uint8_t, makoto_10photometry_8contrast_preview(a[i], b[i]))
BATCH(reference_meter, uint16_t, makoto_10photometry_5meter_score((mk_s0){a[i], b[i]}))
BATCH(fitted_meter, uint16_t, makoto_10photometry_5meter_preview((mk_s0){a[i], b[i]}))
BATCH(reference_calibration, uint16_t, makoto_10photometry_11calibration_corrected(a[i]))
BATCH(fitted_calibration, uint16_t, makoto_10photometry_11calibration_preview(a[i]))
