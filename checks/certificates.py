"""Regenerate the portable certificates. Uses only the Python standard library."""
import json
import sys
from itertools import zip_longest
from pathlib import Path
from verify_6_5 import count_from_product, v2
from verify_6_6 import lift, section_prefix

def block_arithmetic(modulus):
    def normal(coefficients):
        values = [a % modulus for a in coefficients]
        while values and values[-1] == 0:
            values.pop()
        return values

    def add(x, y):
        return normal(a+b for a,b in zip_longest(x, y, fillvalue=0))

    def neg(x):
        return normal(-a for a in x)

    def mul(x, y):
        values = [0] * (len(x)+len(y))
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                values[i+j] += a*b
        return normal(values)

    def qmul(x, y):
        a,b = x
        c,d = y
        cross = [0] + normal(2*i for i in mul(b,d))
        return add(mul(a,c),neg(cross)), add(cross,add(mul(a,d),mul(b,c)))

    # Exponentiation by binary powering with W^2=2T(W-1).
    base, power, e = ([-1],[1]), ([1],[]), 1023
    while e:
        if e & 1:
            power = qmul(power,base)
        base = qmul(base,base)
        e //= 2

    def sections(row, digit, normalized):
        a,b = [],[]
        for value in reversed(row):
            cross = [0] + normal(2*i for i in b)
            a,b = add([value],neg(cross)),add(a,cross)
        a,b = qmul(power,(a,b))
        if normalized:
            return add(a,mul([0 if digit else -2,2],b))
        return add([] if digit else a,[0]+b)

    def block(row):
        for d in (0,1,1):
            row = sections(row,d,True)
        return row

    seed = [1]
    for d in (0,1,0,0,0,1):
        seed = sections(seed,d,False)
    assert not seed or seed[0] == 0
    return seed[1:],block

def certificates():
    modulus = 2**24
    seed, block = block_arithmetic(modulus)
    _, small = block_arithmetic(4)
    after = block(seed)
    delta = [(a-b)%modulus for a,b in zip_longest(after,seed,fillvalue=0)]
    assert delta[0] == 2**22 and not any(delta[1:])
    basis = [small([0]*i+[1]) for i in range(4)]
    assert basis == [[1],[2],[],[]]
    ev = sum(a*2**i for i,a in enumerate(seed)) % modulus
    assert ev == 1024 + 2**23
    direct = {}
    for n in (34,418):
        c = count_from_product(1023,n)
        direct[str(n)] = {"count":str(c),"v2_count":v2(c),"u":v2((c >> v2(c))-1)}
    assert [direct[str(n)]["u"] for n in (34,418)] == [13,12]
    seeds = {}
    for m in range(6,256,8):
        n = 48 if m % 16 == 6 else 12
        coefficients = section_prefix(m,n,n.bit_length(),9)
        seeds[str(m)] = {"n":n,"y_coefficients_mod_512":list(coefficients)}
    witnesses = {}
    for m in (6,14,22,30,254,262,270):
        n,length = lift(m,40)
        witnesses[str(m)] = {"n":n,"length":length,"bits":40}
    return {"6.5":{"modulus":modulus,"q":seed,"Fq":after,"E_q":ev,"basis_mod_4":basis,
                    "literal_Euler_products":direct},
            "6.6":{"exceptional_seeds":seeds,"exceptional_witnesses":witnesses}}

if __name__ == "__main__":
    result = json.dumps(certificates(),sort_keys=True,indent=2)+"\n"
    path = Path(__file__).with_name("certificates.json")
    if sys.argv[1:] == ["--generate"]:
        path.write_text(result)
    elif sys.argv[1:]:
        raise SystemExit("Usage: certificates.py [--generate]")
    elif path.read_text() != result:
        raise SystemExit("Certificate mismatch")
    else:
        print("All stored certificate fields reproduced.")
