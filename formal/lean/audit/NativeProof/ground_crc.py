"""Specialize exact recursive equations to the standard closed CRC fixture."""
def generate():
    data = list(b"123456789")
    crc=65535
    steps=[]
    for n,byte in enumerate(data,1):
        initial=crc^(byte<<8)
        prev=initial
        for count in range(9):
            val=prev if count==0 else ((prev<<1)&65535) ^ (4129 if prev&32768 else 0)
            positive=f"bit{n}_{count}"
            lemma=f"private theorem {positive} : m_literal.sf_bits {initial} {count}={val} := by\n"
            if count:
                lemma+=f"  rw [m_literal.sf_bits.eq_1,dif_pos (by decide),dif_neg (by decide)]\n  dsimp only\n  rw [show ({count}:Int)-1={count-1} by decide,bit{n}_{count-1}] <;> decide\n"
            else:
                lemma+="  rw [m_literal.sf_bits.eq_1,dif_pos (by decide),dif_pos (by decide)]\n"
            steps.extend([lemma,"\n"])
            prev=val
        s=str(data[:n])
        steps.append(f"private theorem crc{n} : m_literal.sf_crc {s} = {prev} := by\n")
        steps.append(f"  rw [m_literal.sf_crc.eq_1,dif_pos ((element_domain {s} 0 255).mp (by decide)),dif_neg (by decide)]\n")
        last="crcEmpty" if n==1 else f"crc{n-1}"
        steps.append(f"  dsimp only\n  rw [show subrange ({s} : List Int) 0 (len ({s} : List Int)-1)={str(data[:n-1])} by decide,{last}]\n")
        steps.append(f"  change m_literal.sf_bits {initial} 8={prev}\n  exact bit{n}_8\n\n")
        crc=prev
    return "".join(steps)
