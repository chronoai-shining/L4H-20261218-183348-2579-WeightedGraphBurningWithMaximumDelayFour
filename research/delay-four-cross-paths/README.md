# Using a source on both sides of a path attachment

At an even-square order $4q^2$ with $q\ge4$, a connected graph covered by one long path and three vertex-disjoint paths of at most two vertices satisfies Yu’s delay-four deadline of $4q$ rounds. The path supports may overlap among the three short paths, provided each is disjoint from the long path. This settles the earlier exceptions $(1,2,2)$ and $(2,2,2)$ for connected graphs. [Yu, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10) · [Earlier allocation result](https://github.com/lean4human/L4H-20261218-183348-2579-WeightedGraphBurningWithMaximumDelayFour/pull/3#issuecomment-7872583706)

Connectedness supplies an edge from a vertex of the long path to an endpoint of a short path. Use the earliest source on the long path, near the attachment, so it can reach every vertex of the attached path. After reserving up to four unit windows, the remaining window widths admit a subset sum within two of any desired prefix length. This permits an interval placement that reaches the junction and leaves no gap along the long path. Reserve the last rounds for the at most four vertices outside the two paths. The proofs use the frozen legal-calendar and completion predicates.

The more general endpoint attachment theorem works for any attached path with fewer than $q$ vertices if the two paths leave at most four other vertices. In particular, it covers the remaining $(2,2,4)$ profile when $q\ge5$ and the long path links to an endpoint of the four-vertex path. Other connections in that profile and general connected graphs remain open in this argument.

## Replay

Use the pinned Lean 4.35.0 and Mathlib environment from the topic root.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH) || exit
build_dir=$(mktemp -d) || exit
cp lean/targets/proposition/Target.lean research/delay-four-cross-paths/*.lean "$build_dir/"
pr_repo=chronoai-kai/L4H-20261218-183348-2579-WeightedGraphBurningWithMaximumDelayFour
pr_head=992b86e917a2044994336358d51a03a91018ced0
for name in Legalization WalkCapacity WalkCalendar; do
  curl -fsSL "https://raw.githubusercontent.com/$pr_repo/$pr_head/research/delay-four-covering-walks/$name.lean" -o "$build_dir/$name.lean" || exit
done
cd "$build_dir" || exit
export LEAN_PATH="$PWD:$mathlib_path"
for name in Target Legalization WalkCapacity WalkCalendar CrossPathPlacement CrossPathCalendar CrossPathSpecialization CrossPathGraph; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true -o "$name.olean" "$name.lean" || exit
done
```

Codex developed and verified the new proof. The previous source calendar and legalization work is credited in the original pull request. Original additions are licensed under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

## All connected four-path covers of order at least 64

Lean verifies Yu’s delay-four bound for every connected graph of order at least 64 that has a cover by four vertex-disjoint paths. The unrestricted bound for connected graphs remains open.

The remaining even-square case has shorter path sizes $(2,2,4)$. A boundary edge joins the long path to one of the short paths. When it reaches the four-vertex path, the oldest source spreads in both directions from the attachment. When it reaches a two-vertex path, a radius-one window covers three vertices of the four-vertex path, and three unit windows cover the other three vertices. The available windows then cover the long path on both sides of the oldest source for even-square orders at least 100. [Earlier four-path allocation proof](https://github.com/lean4human/L4H-20261218-183348-2579-WeightedGraphBurningWithMaximumDelayFour/pull/3#issuecomment-7868856293)

For the combined theorem, include the Lean files in `research/delay-four-even-squares` in the replay directory. After building the modules above, use the same Lean command to build `FourPaths`, `EvenSquareAllocation`, `Order64Witnesses`, `Order64Check`, `EvenSquareCalendar`, `LastProfile`, `LastProfileApplication`, `Order64Certificates`, `Order64Verify`, `Order64Graph`, and `AllFourPaths` in that order. For both order-64 witness files, add `-DmaxRecDepth=8192`. The combined result is `DelayFour.connected_four_paths_ge_sixty_four`.

At order 64 the final profile consists of paths with 56, 2, 2, and 4 vertices. The Lean kernel checks 448 calendars, one per possible boundary edge from the longest path to a short path. Each calendar supplies a source and a route for every vertex. The graph theorem transports the certificates to any graph with this path cover and a suitable boundary edge. Connectedness supplies that edge. Run the included Python generator followed by the Lean checks to independently reproduce the certificate table.

## All orders for connected four-path covers

The declaration `DelayFour.connected_four_path_bound` proves Yu’s delay-four deadline at every order for connected graphs covered by four vertex-disjoint paths. The previous theorem handles orders at least 64. The proof for smaller orders reuses the earlier interval allocation away from even squares and assigns one source per vertex at order four.

At orders 16 and 36, Lean checks every sorted positive size profile. The profiles with exact disjoint interval allocations use the corresponding path calendars. Eleven remaining profiles require cross-path coverage. Connectedness supplies an edge from the shortest path to another path. Lean checks 396 calendars indexed by that boundary edge and verifies a route for every vertex under each calendar. The route lengths give activation within the prescribed round bound in the frozen model.

Build the modules for the preceding theorem and then `SmallPathData`, `SmallPathPacking`, `SmallPathVerify`, and `FourPathBound`. Use the same trust-zero and warning settings. The included `generate-small.py` regenerates the certificate table. The graph bound without a four-path cover remains open.

## Connected graphs with independence number at most four

The declaration `DelayFour.connected_independence_at_most_four` proves Yu’s bound for every connected graph whose independent sets have at most four vertices. Its hypothesis says that every five distinct vertices contain an adjacent pair. In a path partition with the fewest parts, the selected first vertices are independent. An edge between two first vertices would join the reversed first path to the second and decrease the number of parts. Thus there is a partition into at most four paths, as in the undirected case of the Gallai–Milgram path partition theorem.

At order at least four, split paths into exactly four nonempty pieces and apply `DelayFour.connected_four_path_bound`. At smaller orders, assign each vertex its own source. To replay the corollary, build `IndependenceBound` after `FourPathBound` using the same Lean command and warning settings.
