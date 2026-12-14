#set document(title: "One stage of binary folding", author: "DriftLab")
#let ink = rgb("#162e44")
#let mid = rgb("#485f74")
#let teal = rgb("#006e68")
#let pale = rgb("#e9f5f2")
#let rule = rgb("#cddce2")
#let rust = rgb("#9b4924")
#let sans = "Avenir Next"
#let label(body, color: teal) = text(body, font: sans, fill: color, size: 8.4pt, weight: "bold", tracking: 0.8pt)
#set page(paper: "us-letter", margin: (top: 62pt, bottom: 55pt, x: 54pt),
  header: context [
    #label[DRIFTLAB  /  PROTOCOL NOTE] #h(1fr) #label(color: mid)[BINARY FOLDING    /    ONE STAGE]
    #v(-3pt)
    #line(length: 100%, stroke: 0.65pt + rule)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.65pt + rule)
    #v(-3pt)
    #text(font: sans, size: 8.5pt, fill: mid)[Design proposal   /   13 December 2026] #h(1fr)
    #label(color: ink)[#counter(page).display("01")  /  #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.8pt, fill: ink, lang: "en")
#set par(leading: 0.6em, spacing: 8pt, justify: false)
#show math.equation: set text(font: "New Computer Modern Math")
#show math.equation.where(block: true): set block(above: 6pt, below: 6pt)
#show raw: set text(font: "Menlo", size: 0.83em, fill: ink)
#set list(spacing: 5pt, indent: 4pt, body-indent: 7pt)
#let title(k, t) = [
  #label(upper(k))
  #v(1pt)
  #text(font: sans, fill: ink, size: 22pt, weight: "bold", t)
  #v(4pt)
]
#let head(t) = block(above: 12pt, below: 4pt, sticky: true)[#text(font: sans, fill: teal, size: 12pt, weight: "bold", t)]
#let note(body) = block(width: 100%, inset: (x: 12pt,y: 9pt), fill: pale, stroke: (left: teal + 2pt), above: 10pt, below: 9pt)[#body]
#let fine(body) = text(body, size: 9.8pt, fill: mid)
#let tbl(cols, ..cells) = block(above: 9pt, below: 8pt)[
  #set text(size: 10.2pt, font: "Helvetica Neue")
  #set par(leading: 3pt)
  #table(columns: cols, stroke: none, align: (x,y) => if x == 0 {left+horizon} else {center+horizon},
    fill: (x,y) => if y == 0 {ink} else if calc.odd(y) {rgb("#eff4f7")} else {rgb("#f8fafb")},
    inset: (x: 5pt, y: 5.3pt),
    ..cells.pos().enumerate().map(((i,c))=> if i < cols.len() {text(c,fill: white,weight: "bold", size: 9.3pt)} else {c}))
]
#let pos(x,t) = block(width: 100%, fill: rgb("#f0f5f8"), inset: 7pt)[#align(center)[#label(x) #linebreak() #text(size: 10.6pt,t)]]
#let arrow = align(center+horizon)[#text(size: 15pt, fill: teal)[→]]
#let src(t) = [#v(1fr)#fine(t)]
#title("01   /   Recommendation", "One stage of binary folding")
#text(size: 14.2pt)[Keep the entry anchors throughout. Batch only fresh equations, at the start of the next fold. Leave the last batch separate at exit.]

#grid(columns: (1fr,18pt,1.13fr,18pt,1.11fr),align:horizon,
 pos("ENTRY", [10 full points]),arrow,
 pos("FOLDS 1 TO 3",[3 fresh points each]),arrow,
 pos("FOLD 4",[5 fresh points]))
#note[*One fixed schedule.* Send one value per entry point, then one slope per anchor per fold. Send two fields per fresh point. The prover never chooses which equations survive. The verifier needs no retention mask.]

#head[What to take from each design]
*Codex supplies the order.* Entry points precede the input reduction. Every new answer is fixed before the fold challenge. Only fresh equations join the running sumcheck inside the stage. The next round applies the mix before receiving a message. The last fold returns all remaining equations separately.

*Carbon supplies the decomposition.* Separate the ordinary sumcheck, inherited evaluations, fresh probes, fold and retirement. Use one challenge across the algebraic tests. Recover the original columns from a known exit column and a partial word by punctured decoding.

#head[The measured tradeoff]
#tbl((1.8fr,.65fr,.98fr,.55fr,.6fr),
  [Rule], [Entry], [Fresh by fold], [Fields], [Bytes],
  [Flexible subsets], [9], [3, 3, 3, 3], [74], [1,184],
  [Promote all of fold 2], [9], [3, 3, 3, 3], [75], [1,200],
  [*Entry anchors only*], [*10*], [*3, 3, 3, 5*], [*78*], [*1,248*],
  [Same fresh count everywhere], [11], [3, 3, 3, 3], [79], [1,264])
#fine[Four folds, list cap $2^414$, tag pass rate $1/512$. Probe data only, 16 bytes per field. All four use the same sufficient per-query ceiling. The flexible schedule is a search result from the local notes, with no optimality claim.]

#head[What the simpler rule buys]
I would spend the extra 48 bytes over Carbon’s schedule to keep a single kind of anchor. A fixed promotion on fold two is the strongest rival. It saves those bytes but gives fresh probes two roles and changes the number of live slopes halfway through a stage. With the entry rule, the anchor update is a fixed loop over ten identifiers. Only the fresh answer vector changes length at exit.

#fine[The 74-field schedule keeps two probes from fold two for one fold, then replaces them with three from fold three.]

#src[Scope. One stage on a fixed partial word. Commitment, hashing and links to later stages are outside this model. The recovery argument assumes a punctured decoder and awaits formal verification.]

#pagebreak()
#title("02   /   Interface", "What crosses a fold boundary")
Let $F$ have size $q$. A table has $2^b$ columns of length $2^m$ and $M=b+m$ Boolean coordinates. A linear code encodes each column at the same $n$ positions. A fixed partial word $W$ holds the tuple of all lanes at a position or one erasure for the whole tuple. The extractor and the analysis can read this word. The algebraic verifier carries only claims. The word associated with each identifier must be fixed before its entry draw.

#head[The three pieces of the claim]
#tbl((1.05fr,2.35fr,1.7fr),
  [Object], [Meaning], [Lifetime],
  [Ordinary relation $E$], [One functional and its target], [Updated every fold],
  [Live equations $A$], [One suffix and target per entry point], [Entire stage],
  [Pending vector $D$], [Fresh functionals and their targets], [Until the next consumer])
Write each equation as a residual that must vanish. A functional may depend on public parameters accumulated so far. The ordinary relation must support the sumcheck split below and addition of linear evaluation residuals. Carry the layout and the oracle prefix alongside these data.

#head[What the entry answers fix]
Draw $u$ independent uniform full points in $F^M$ on one key. Receive one claimed multilinear evaluation per point. Bind the entire answer vector before any input checks. Each point becomes a live anchor. Only these anchors receive slopes later. Start with an empty pending vector. An external input reduction must preserve the live equations and pay for its own errors.

#head[The same state, one dimension smaller]
Write a parent as two halves $(U,V)$. Its child at $r$ is
$ H_r = (1-r)U + r V. $
Apply this linear combination to each available tuple in $W$, leaving erasures unchanged. The next split only reindexes the lanes. All folds use the same positions and agreement thresholds. No word is sent in a round.

If the parent anchor is $((a,z),y)$, its identity stays fixed while its leading coordinate is removed. A slope $Delta$ produces the new equation
$ tilde(H)_r (z) = y + (r-a) Delta. $
Here a tilde denotes multilinear extension. The honest slope is $tilde(V)(z)-tilde(U)(z)$. This formula also works at $a=0$ and $a=1$.

#note[*Algebra and extraction stay separate.* Sumcheck only sees the relation and a way to split its table. The stage proof interprets that table against $W$. Recovery receives an exit column and returns a candidate entry table. No inner reduction asks for a decoded parent.]

#head[Entry condition for this note]
Use the stated ordinary relation directly at entry. If a prior test reduces a different predicate to it, that test must rule out a false positive on the unique pinned table. A proof of that test lies outside this stage.

#src[Codex, list-folding §42 and binary-fold pp. 3–4. Carbon, binary-fold-decomposition §§2–3. The fixed word is an explicit premise, including its erasure pattern.]

#pagebreak()


#title("03   /   Transcript", "One fold, in execution order")
Use independent typed random oracles at each site. A key includes the stage statement and word identifier, parameters, fold index, and the full prior messages, keys and answers. Prefixes have one canonical encoding. Each new key returns a uniform value of its output type. Everyone can query every site at any time.

#head[1    Consume the previous batch]
At the start of fold $i$, add $lambda dot D$ to $E$ and clear $D$. Apply the weights to both the functional and the target. At entry there is nothing to do. A multilinear evaluation can join a sumcheck by adding the equality polynomial times the table, of individual degree at most two. Require compatible layouts and an ordinary degree ceiling $d$ that still holds.

#head[2    Bind the ordinary polynomial and the slopes]
For any parent $P=(U,V)$ require a polynomial $s_P$ of degree at most $d$ with
$ E(P)=s_P (0)+s_P (1)-T, quad s_P (r)=S_r (H_r (P)). $
Here $T$ is the current target. The prover sends $g$ of degree at most $d$ with $g(0)+g(1)=T$, and one slope per anchor. Bind these together. A malformed message cannot pass verification. The child functional $S_r$ must be available from the public data.

#head[3    Bind fresh answers before trying a nonce]
Query the probe function on that prefix for $z_i$ independent suffix points $p_j in F^(M-i)$. Send a single vector $e$ of endpoint pairs $(u_j,v_j)$ claiming evaluations of $U,V$ at these points. For each reply the only further choice for this fold is a nonce $nu in {0,...,N-1}$.

#head[4    Draw once per distinct reply and nonce]
The next key binds the full prefix, $e$ and $nu$. Its answer is a tag uniform in $0,...,P_"tag"-1$, a uniform scalar $r$, and one independent uniform weight per fresh point on interior folds. Require tag zero. Use the same $r$ for every split. Project the anchors as on page 2 and return
$ E'(h) = S_r (h) - g(r), quad D'_j (h) = tilde(h)(p_j) - ((1-r)u_j + r v_j). $

#note[*Exactly one delay.* Return the weights with the pending equations. Apply them before the next message. No separate key allows another trial of the weights at fixed $r$. The prover may inspect the entire tuple before selecting a nonce. At exit draw no weights. Preserve $E'$, every anchor and every $D'_j$ separately.]

#tbl((1.3fr,.65fr,.65fr,.65fr,.65fr,.65fr),
 [Per step], [Entry], [Fold 1], [Fold 2], [Fold 3], [Fold 4],
 [Batch consumed], [–], [0], [3], [3], [3],
 [Slopes sent], [0], [10], [10], [10], [10],
 [New values sent], [10], [6], [6], [6], [10])
#src[The transcript describes deterministic recomputation at verification. Only messages and selected nonces travel with the proof. See Codex, list-folding §§42, 53–54, 60 and Carbon, binary-fold-decomposition §3.]
#pagebreak()
#title("04   /   Parameters", "Derive the counts before verification")
Fix $q=2^128$, $b=4$, $m=14$, $n=65536$, $d=3$. Use a cutoff $f=17407$ and ramp width $w=95$. Assume at most $L_i=2^414$ tables have at least $f+1$ joint matches at each width $i=0,...,b$, for every permitted word and fold path. The cap on a single column alone would need a transfer argument. Set
$ B = max(6,d,(n-f)/w) = 48129/95, quad theta = 1/P_"tag" = 1/512, quad N = 128 P_"tag". $

#head[How many candidates can share the entry answers?]
Take the smallest positive entry count $u$ worth trying from the uniqueness condition
$ 32 q binom(L_0,2) (M/q)^u <= 1. $
For each depth $i$ let $m_i=M-i$. Count unordered pairs of distinct children at the same scalar path, over *all* $q^i$ paths. For a fixed path, to survive common anchor targets a pair must agree at all $u$ suffixes. Each nonzero multilinear difference vanishes with probability at most $m_i/q$. Simultaneous bounds on these counts are
$ C_i = floor(q^i binom(L_i,2) min(1, 32 q (m_i/q)^u)). $
Markov's inequality costs at most $1/(32q)$ per depth. A union bound for entry uniqueness costs the same. No conditioning on the prover's chosen slopes or scalar path is needed.

At a prefix of length $i-1$, let $k_r$ count children with at least $f+1$ matches passing the live anchors at $r$, before ordinary and fresh tests. Then $sum_r binom(k_r,2) <= C_i$. Summing $k_r$ and using Cauchy–Schwarz gives the following cap, also using the list size and $k <= 1+binom(k,2)$.
$ K_i = min(q L_i, q+C_i, floor((q+sqrt(q^2+8q C_i))/2)). $

#head[Two tests per fold, in units of $1/q$]
#tbl((.48fr,1.1fr,.57fr,1fr,1fr),
 [Fold], [Cap on $K_i/q$], [Fresh], [Probe key], [Nonce key],
 [1], [1], [3], [0.818327], [0.991447],
 [2], [1], [3], [0.682245], [0.991447],
 [3], [$1+2^(-24)$], [3], [0.562153], [0.991447],
 [4], [$3.267 times 10^15$], [5], [$2.70 times 10^(-29)$], [0.989494])
#fine[Key bounds shown rounded. Entry uses at most $5/32$ in these units. The final candidate cap makes the interior mixing estimate alone exceed $6 times 10^12$. This estimate cannot justify retiring the final five.]

#head[One deterministic selection rule]
Uniqueness alone needs eight points here. Discard $u$ if a nonce test fails. For each remaining $u$ use the least positive $z_i$ passing the probe test on page 6. Minimize $(b+1)u+2 sum_i z_i$ with ties going to smaller $u$. Stop once even one fresh point per fold cannot improve the total. Publish the result as part of the fixed stage parameters.

#src[Codex, list-folding §§32, 43–44, 51, 54. The arithmetic uses the exact integer caps before rounding for display.]
#pagebreak()


#title("05   /   Potential", "Count accidental matches on the true path")
The decision argument in Codex excludes the correctly folded table. Extraction has one more concern. A false position of the original word can become a match after folding. Too many such matches can hide the positions from which the extractor should recover the original columns.

#head[One scalar for each boundary]
On a good entry draw, at most one table matches $f+1$ or more positions and all entry answers. If this table also satisfies the original relation, take it as the reference $R_0$. Let $t$ be its actual number of joint matches. Otherwise there is no reference. Fold $R_0$ along the scalar path to obtain $R_i$, independently of subsequent claims. The proof can refer to this table before the extractor knows it.

Let $x_i (h)$ count matches against the folded partial word. Define a baseline and a ramp
$ c_i (h) = cases(t & "if there is a reference and " h=R_i, f & "otherwise",) quad
 V_c (x) = min(1, max(0,x-c)/w). $
The potential is the maximum of $V_(c_i (h)) (x_i (h))$ over tables satisfying the live claims, with empty maximum zero. At an interior boundary use the ordinary equation after consuming the pending mix. At exit require the separate equations. Before the mix the separate equations give a useful intermediate maximum.

#note[*The initial potential is zero.* Every eligible alternative has at most $f$ matches. The reference starts exactly at $t$. Later, all its original matches survive. Its score grows only with the extra positions that have become matches.]

#head[Why the line bound stays the same]
Fix the parent potential $v$. Give a child at scalar $r$ weight equal to the positive part of its ramp value minus $v$, provided it passes the separate child tests. Otherwise give it zero. Any affine line of tables has endpoints $(U,V)$, hence defines a parent.

*Invalid parent.* If an old anchor fails, the affine discrepancy is nonzero at its old leading coordinate, so at most one scalar survives. If the ordinary equation fails, $s_P - g$ is nonzero by the endpoint sum, giving at most $d$ roots. Simultaneous checks take their intersection. Thus the weight on this line is at most $max(1,d)$.

*Valid parent.* Let $s$ be its matches and $c$ its baseline. Every child baseline is at least $c$. A reference stays a reference. A different line can meet it, raising that child’s baseline. Write $x_r=s+e_r$. Each present mismatch can disappear at only one scalar, so $sum_r e_r <= n-s$. The parent already contributes at least $V_c (s)$. If $s<c$, any positive gain first uses up $c-s$ extra matches at least once. Summed over the line, the positive gains are at most
$ (n-max(s,c))/w <= (n-f)/w <= B. $
#head[A concrete reading of the score]
Suppose the true table agrees at 17,430 positions. If the folded reference agrees at 17,449, its score is $19/95$. An alternative at the same agreement has score $42/95$. The 23 matches already above the cutoff at entry never count as progress toward a failure on the true path.

#src[Adapted from Codex, list-folding §§21, 43–45. The reference baseline $t$ and the terminal use of this score on page 7 are proposed here. The line bound uses only linearity, common positions and fixed erasures.]
#pagebreak()
#title("06   /   Adaptive queries", "Pay once when a key first appears")
#head[From a line bound to a probe bound]
Fix a prefix before the probe key. For given fresh points and reply $e$, take the heaviest eligible child at each scalar, skipping zero weights, and sum their weights to get $S_e$. Use separate tests here. By page 5 every line carries at most $B$. For $B>=6$, the weighted triples inequality bounds $3B(B-1) max(0,S_e - B)$ by the total weight of ordered triples off a common line, with triple weights given by products.

The first two children of any such triple have distinct scalars. They determine the entire reply by interpolation at the sampled points. The third must agree with their line on each evaluation, although its difference table is nonzero. For a fixed triple this happens with probability at most $(m_i/q)^(z_i)$. There are at most $K_i^3$ triples before sampling. A surviving triple contributes to at most one reply.

#head[How to split the expected gain]
At the probe draw reserve $(theta #text("/") q) max(0,S_e - B)$ per possible nonce for each reply. Sum over *all* replies, even ones never tried. The triple argument bounds the expected reserve. At a new nonce, the separate tests have expected gain at most $(theta #text("/") q) S_e$. Spend the reserve above $(theta #text("/") q) B$.

For an interior mix, a candidate failing separate tests satisfies $E'+lambda dot D'=0$ with probability at most $1/q$ given $r$. A nonzero vector gives one affine constraint, while a zero vector with false ordinary equation cannot pass. Sum over at most $K_i$ scalar–child pairs and include the tag. In units of $1/q$ the two tests are
$ underbrace((N theta K_i^3 (m_i/q)^(z_i))/(3 B (B-1)), "probe key") <= 1,
 quad underbrace(theta (B + K_i/q), "interior nonce key") <= 1. $
Use $theta B$ at exit. Independence of the weights matters. Reusing $r$ fails even for $E'=-r$ and $D'=1$.

#head[Order, retries and the selected path]
On a repeat key, reuse the same answer. For a new key with a missing ancestor, select one such ancestor using the current log. For the prefix ever to verify, its recorded guess must equal that ancestor's hidden answer. Every ancestor answer has maximum atom at most $1/q$. Assign this key that exception bound in place of the ordinary calculation. Inconsistent prefixes cannot verify.

On other new keys with valid past prefixes, use the conditional bounds above. A failed entry cap pays for its entire subtree once. Across the log, sum the reserves and actual gains less the reserves used by tried nonces. This covers all positive gains on any selected ordered path. Each reserve is spent at most once. Include abandoned trials and verifier queries.

#note[*Why the two bounds are separate.* For any set $I$ of tried reply–nonce pairs at one probe key, the sum of their conditional gain bounds is at most
$ |I| theta/q (B + K_i/q) + N theta/q sum_e max(0,S_e-B). $
For an interior fold this holds for any selected set of ordered keys. The second term is priced once at the probe draw. The first is priced once per distinct nonce key.]

#src[Codex, binary-fold §§6–11 and Drift/Coding/Triples.lean, weighted_code_line_triples_all. Carbon, Carbon/RetireBatch.lean. Full prefixes and independent uniform output components are essential here.]
#pagebreak()


#title("07   /   Optional exit test", "Recover the table in one pass")
The folds may stop with an unresolved boundary. For a concrete knowledge claim, consider a separate consumer that fixes one exit column $h$, verifies every final equation on it, then draws $j$ distinct uniform positions. Each must be present and match the encoding of $h$ after folding. This thought experiment assumes access to the fixed word. It specifies no mechanism for implementing that access.

#head[The extractor]
Form $S$ from *all* available matches of the encoded exit column against the folded word. Write $x=|S|$. Run a punctured unique decoder on each original lane restricted to $S$. Check code membership, re-encode, recount joint agreement, and verify the input relation, entry answers and fold to $h$. Return the table only if all checks pass.

Assume the decoder succeeds with $e$ or fewer errors when $x>=d_0+2e$, where $d_0<=f+1$. For a subcode of a Reed–Solomon code one can use the dimension of the ambient code as $d_0$, then check the extra constraints. This is a separate hypothesis from the list sizes. The extractor never enumerates that list.

#head[What must already have been paid on a failure?]
If $h$ is the true folded reference, all $t$ original matches belong to $S$. Each lane has at most $x-t$ errors. If recovery fails, integrality gives
$ x<d_0+2(x-t) quad ==> quad 2(x-t)>=x-d_0+1>=x-f. $
The reference's score is therefore at least $min(1,max(0,x-f)/(2w))$. For any other candidate the ordinary ramp already dominates this. This is the only place the width doubles. The fold line bound and probe counts stay unchanged.

For a fixed candidate with failed recovery, the extra gain from acceptance is at most one minus this lower bound. Set $A=f+2w$. In units of $1/q$ require
$ q max_(0<=x<=n) (1-min(1,max(0,x-f)/(2w))) binom(x,j)/binom(n,j) <= 1. $
Below $f$ the hit probability increases. On the ramp compare successive values of $(A-x) binom(x,j)$. One maximizing integer is $min(n,A-1,max(f,floor(j(A+1)/(j+1))))$.

#note[*Conditional knowledge claim.* Let $Q$ count distinct stage keys, including the optional test and verification. Acceptance without successful recovery needs a paid exception or at least one unit of total gains. By conditional expectation at first queries, its unconditional probability is at most $bb(E)[Q]/q$. With no exit test this argument gives only the boundary potential and the outstanding equations.]

#head[What this avoids]
An extractor that relies on several accepting continuations would require access to the prover beyond the completed log. Here one scan identifies $S$, then one decoding call per lane suffices. This changes the code requirement. If the punctured decoder is unavailable, the fold analysis still applies, but the recovery conclusion does not follow.

#src[Carbon, stage-probe-budgeting §5, supplies the punctured decoder idea. Codex, list-folding §§34, 45, 55–62, supplies the terminal test and alternatives using replay. This proposal does not use replay.]
#pagebreak()
#title("08   /   Measurements", "Where the strict rule costs something")
#head[Communication and work in the four-fold example]
There are $10+4 times 10+2(3+3+3+5)=78$ probe fields. With three free fields per cubic and a 16-bit nonce per fold the combined cost is $1248+192+8=1448$ bytes. This excludes other proof components, including the exit column. The honest mean is at most 512 nonce trials per fold. For one fixed reply the chance of exhausting all 65,536 trials is below $2^(-184)$.

Using Carbon's column summaries, contract the final $m$ variables once per point when it is drawn. The remaining small vector suffices for every later slope. In units of a pass over the original table, the leading probe work is $u + sum_(i=1)^b z_i / 2^(i-1)$. The entry rule costs *15.875* passes and promoting fold two costs *14.625*. These are operation estimates and omit small-vector updates and sumcheck.

#head[How often does more flexibility pay?]
#tbl((1.75fr,.77fr,.72fr,.73fr,.77fr),
 [List exponents and depth], [Promote], [Entry only], [Equal interior], [All equal],
 [414, depth 4], [75], [78], [78], [79],
 [1534, depth 4], [165], [168], [168], [169],
 [414, depth 6], [120], [126], [134], [139],
 [800, 800, 600, 500, 400], [96], [96], [99], [99])
#fine[Probe fields. The first column of counts allows any fresh subset to become permanent anchors. The last three use only entry anchors. The last profile lists caps from entry to exit. Use $P_"tag"=512$ and page 4's $B$ except for 1534, which uses 2048 and 2045.]

Across 15 four-fold cases the entry rule costs 1–3 fields over permanent promotions and 1–4 over Codex's flexible search. Promoting all of fold two ties the best permanent schedule in 14 cases. Equal interior counts tie unrestricted entry-only counts in all 15. At depth six the counts $(4,3,3,3,3,5)$ save eight fields over forcing equal interiors. Fix the rule and derive the counts.

#head[Testing straight-line recovery]
#tbl((.9fr,.75fr,.58fr,.7fr,.8fr,1.27fr),
 [Positions $n$], [$f+1$], [$w$], [Decision], [Recovery], [Bound at old count],
 [65,536], [17,408], [95], [67], [67], [0.823400],
 [65,536], [17,408], [384], [67], [68], [1.922912],
 [4,194,304], [39,334], [2,032], [19], [20], [1.304597],
 [4,194,304], [39,334], [1,016], [19], [19], [0.999574])
#fine[Decision uses width $w$, recovery uses $2w$ at exit. Last column in units of $1/q$ for recovery at the decision count. With $w=95$ even 66 positions cost 3.108700 in these units.]

For the larger example with list cap $2^1534$, keeping 19 positions is possible with $w=1016$ and a fold tag divisor of 4096 instead of 2048. This doubles the expected fold trials. Alternatively, leave the folds alone and attach one independent tag bit to the whole position sample. Bind the column and an 8-bit nonce in this test key, allowing 256 trials. Requiring tag zero halves 1.304597 to 0.652298 per key, with mean work at most two trials.

#src[Sources for the two formats are Codex, list-folding §§33–36, 51, and Carbon, stage-probe-budgeting §4. These are conditional examples. No code construction or concrete deployment is certified here.]
#pagebreak()


#title("09   /   DriftLab", "What I would implement next")
#head[One stage made from ordinary reductions]
Use an entry reduction, one fold definition instantiated at each remaining dimension, and a separate exit consumer for the optional test. Compose the parts with #raw("Reduction.compose"). Each fold's message is the ordinary polynomial, the slopes, the fresh endpoint pairs and the selected nonce. The two oracle queries belong to that fold. The cost of mixing belongs to the nonce that supplied the weights, even though the next consumer applies them.

#tbl((.8fr,3.5fr),
 [Boundary field], [Proposed interpretation in the complete example],
 [Public], [Input claim, word identifier, current equations and prefix from page 3],
 [Private], [Honest table, column summaries and any prover coins],
 [Witness], [An original table satisfying the input predicate and agreement threshold],
 [Potential], [One for a valid returned table, otherwise the maximum on page 5])

The exit consumer sees the disclosed column, runs recovery during extraction and returns the original table. Earlier extractors pass it through unchanged. On failure the framework propagates absence. A genuine input witness has value one throughout, so the witness-dependent branch adds no positive drift. On the other branch, page 5 applies even if no witness is returned. Sumcheck can remain oblivious to decoding.

#head[What still needs a proof]
The public state alone cannot establish that arbitrary incoming prefixes were reached. Either prove the drift inequality for the composite stage first or check prefix consistency in the boundary proof using the log. In the latter approach, separate impossible histories and pay a guessed predecessor or failed cap once where it first matters. Test the simple composite first. The argument on pages 5–7 is for a whole stage. It does not assert a Lean theorem for arbitrary intermediate inputs.

#head[Reproduction and limits]
Run #raw("python3 folding_plan.py") beside this note. It uses exact rational comparisons, with rounding only for display. It also checks 10,755 small repetition-code line cases including 8,340 crossings, the terminal maximum through length 19, and 97,878 unsafe decoder parameter cases. The script checks the inequalities in these cases. It supplies neither a code theorem nor a proof of adaptive composition.

The reference runs in the Epoch workspace are
#block(fill:rgb("#f0f5f8"),inset:8pt,width:100%)[
#raw("python3 Codex/list-folding-budget.py --pinned --knowledge --explain") \
#raw("python3 Codex/list-folding-budget.py --policies") \
#raw("python3 carbon/optimize-stage-schedules.py")
]
#fine[The flexible totals are taken from the second run. The local script independently searches the entry rule, uniform counts and permanent promotions, including the fixed fold-two rule. The comparison is within these sufficient bounds and assumes at least one fresh point per fold.]

#src[DriftLab, library/Core.lean, Boundary, Reduction, Sound and KnowledgeSound. See also experiments/Folding.md for the log argument. No change to the library or to the examples is part of this proposal.]
