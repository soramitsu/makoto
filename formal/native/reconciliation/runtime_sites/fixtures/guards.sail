function AArch32_S1WalkLD() = {
  assert(constraint((0 <= 'baselsb & 'baselsb <= 39)));
  assert(constraint((0 <= 'indexlsb & 'indexlsb <= 'indexmsb & 'indexmsb < 32)));
  assert(constraint((0 <= 'indexlsb & 'indexlsb <= 39)));
}

function AArch32_S2Walk() = {
  assert(constraint((0 <= 'baselsb & 'baselsb <= 39)));
  assert(constraint(40 >= 'indexmsb - 'indexlsb + 1 + 3));
  assert(constraint((0 <= 'indexlsb & 'indexlsb <= 39)));
}

function AArch64_LeafBase() = {
  assert(constraint((0 <= 'leafsize & 'leafsize <= 47 & 47 < 'N)));
}

function AArch64_S1SLTTEntryAddress() = {
  assert(constraint(56 >= 'msb - 'lsb + 1 + 'descsizelog2));
}

function AArch64_S2SLTTEntryAddress() = {
  assert(constraint(56 >= 'msb - 'lsb + 1 + 'descsizelog2));
}

function AArch64_TTEntryAddress() = {
  assert(constraint(56 >= 'msb - 'lsb + 1 + 'descsizelog2));
}

function AddPAC() = {
  assert(constraint((0 <= 56 - 'bottom_PAC_bit - 1 & 56 - 'bottom_PAC_bit - 1 < 64)));
  assert(constraint((0 <= 64 - 'bottom_PAC_bit - 1 & 64 - 'bottom_PAC_bit - 1 < 64)));
  assert(constraint((0 <= 'bottom_PAC_bit & 'bottom_PAC_bit <= 54)));
}

function Auth() = {
  assert(constraint((0 <= 56 - 'bottom_PAC_bit - 1 & 56 - 'bottom_PAC_bit - 1 < 64)));
  assert(constraint((0 <= 64 - 'bottom_PAC_bit - 1 & 64 - 'bottom_PAC_bit - 1 < 64)));
}

function DecodeBitMasks() = {
  assert(M >= (1 << len));
  assert(constraint('esize * div('M, 'esize) == 'M));
}

function FPConvertNaN() = {
  assert(M == 16 | M == 32 | M == 64);
  match M {
}

function FPDefaultNaN__1() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function FPInfinity() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function FPMaxNormal() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function FPOne() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function FPOnePointFive() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function FPPointFive() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function FPRSqrtEstimate() = {
  assert('N == 16 | 'N == 32 | 'N == 64);
}

function FPRecipEstimate() = {
  assert('N == 16 | 'N == 32 | 'N == 64);
}

function FPRecpX() = {
  assert('N == 16 | 'N == 32 | 'N == 64);
}

function FPRoundBase__1() = {
  assert(N == 16 | N == 32 | N == 64);
  assert(constraint('N - ('E + 'F + 1) >= 0));
}

function FPRoundIntN() = {
  assert('N == 32 | 'N == 64);
}

function FPThree() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function FPTwo() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function FPZero() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function StageOA() = {
  assert(constraint((0 <= 'ia_msb & 'ia_msb <= 55)));
}

function Strip() = {
  assert(constraint((0 <= 56 - 'bottom_PAC_bit - 1 & 56 - 'bottom_PAC_bit - 1 < 64)));
  assert(constraint((0 <= 64 - 'bottom_PAC_bit - 1 & 64 - 'bottom_PAC_bit - 1 < 64)));
}

function VFPExpandImm() = {
  assert(N == 16 | N == 32 | N == 64);
  let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;
}

function execute_aarch32_instrs_CRC32_Op_A_txt() = {
  assert(constraint('size - 1 < 32));
}

