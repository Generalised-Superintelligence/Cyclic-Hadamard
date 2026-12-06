\\ GSI-R-0019, v = 3439, n = 860. PARI/GP (2.15 or later): gp -q check3439.gp
\\ If x conj(x) = 860 with x in Z[zeta_181], then (N(x)), N the relative norm from Q(zeta_181) to its quartic
\\ subfield M, is one of 576 ideals of M (2 is inert, so 2^45 is principal and is left out). The class group of M
\\ is certified, and none of the 576 ideals is principal.
default(parisizemax, 4*10^9);
p = 181; f = polsubcyclo(p, 4); bnf = bnfinit(f, 1);
if (!bnfcertify(bnf), error("class group not certified"));
nf = bnf.nf;
print("M = Q[x]/(", f, "); class group ", bnf.cyc, ", certified");
aut = nfgaloisconj(nf); c = 0;
for (i = 1, #aut, if (aut[i] != 'x && nfgaloisapply(nf, aut[i], aut[i]) == 'x, c = aut[i]));
if (c == 0, error("no complex conjugation"));
pairs = List();
{
  foreach ([5, 43], q,
    my(dec = idealprimedec(nf, q), rel = znorder(Mod(q, p)), cnt = 45 / rel, used = vector(#dec));
    print("prime ", q, ": ", #dec, " primes of M, each below ", cnt, " primes of Q(zeta_181) of relative degree ", rel);
    for (j = 1, #dec, if (used[j], next);
      my(cj = idealhnf(nf, nfgaloisapply(nf, c, dec[j])), l = 0);
      for (i = 1, #dec, if (idealhnf(nf, dec[i]) == cj, l = i));
      if (l == j || l == 0, error("prime fixed by conjugation"));
      used[j] = used[l] = 1;
      listput(pairs, [dec[j], dec[l], rel, cnt])));
}
tot = 0; good = 0;
{
  forvec (s = vector(#pairs, i, [0, pairs[i][4]]),
    my(I = 1);
    for (i = 1, #pairs, my(P = pairs[i]);
      I = idealmul(nf, I, idealmul(nf, idealpow(nf, P[1], P[3] * s[i]), idealpow(nf, P[2], P[3] * (P[4] - s[i])))));
    tot++;
    if (bnfisprincipal(bnf, I, 0) == 0, good++));
}
print("ideal patterns: ", tot, "; principal: ", good);
if (tot == 576 && good == 0, print("no cyclic (3439, 1719, 859) difference set"), error("unexpected count"));
