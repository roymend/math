# Theorem statements

Lean printed the following 484 types from the compiled library. Each name omits the common `TensorFrontier.` prefix. The source link opens the declaration. The build column gives the smallest verification command that includes its audit. See [the build instructions](../README.md) and [the list of external theorems](DEPENDENCIES.md).

The dependency line follows paths through local declarations only. The counts include generated declarations. They do not count lines of proof. Types use Lean's usual pretty printing, which can hide implicit arguments, universe levels and coercions. Read the linked definitions for the models and bounds.

[Angles](#section-angles) · [ArrayTensor](#section-arraytensor) · [Build](#section-build) · [Clique](#section-clique) · [ComparisonSpace](#section-comparisonspace) · [Counting](#section-counting) · [Cubic](#section-cubic) · [Expanders](#section-expanders) · [Format](#section-format) · [GraphPrice](#section-graphprice) · [Hom](#section-hom) · [Model](#section-model) · [Moments](#section-moments) · [OddGraph](#section-oddgraph) · [Param](#section-param) · [Polygon](#section-polygon) · [Rainbow](#section-rainbow) · [Results](#section-results) · [Robust](#section-robust) · [Route](#section-route) · [Sector](#section-sector) · [State](#section-state) · [Wire](#section-wire) · [inner_cat_zero](#section-inner_cat_zero)

<a id="section-angles"></a>

## Angles

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Angles.Cone.cat`](#theorem-angles.cone.cat) | theorem | Mathlib only | [ComparisonCone.lean#L128](../TensorFrontier/ComparisonCone.lean#L128) |
| [`Angles.realize`](#theorem-angles.realize) | theorem | Mathlib only | [EquilateralLink.lean#L91](../TensorFrontier/EquilateralLink.lean#L91) |
| [`Angles.short_span`](#theorem-angles.short_span) | theorem | Mathlib only | [EquilateralLink.lean#L43](../TensorFrontier/EquilateralLink.lean#L43) |

<a id="theorem-angles.cone.cat"></a>

### [`Angles.Cone.cat`](../TensorFrontier/ComparisonCone.lean#L128)

```lean
∀ {D : Type u_1} (L : TensorFrontier.Angles.Link D) (o : D),
  TensorFrontier.CAT0 (TensorFrontier.Angles.Cone o)
```

58 local declarations including the result. No tracked external theorem.

<a id="theorem-angles.realize"></a>

### [`Angles.realize`](../TensorFrontier/EquilateralLink.lean#L91)

```lean
∀ {V : Type uD} [Finite V] (G : SimpleGraph V) [Nonempty V],
  ∃ X x,
    TensorFrontier.CAT0 X ∧
      ∃ x_1, ∀ (i j : V), dist (x_1 i) (x_1 j) = TensorFrontier.Angles.table G i j
```

190 local declarations including the result. No tracked external theorem.

<a id="theorem-angles.short_span"></a>

### [`Angles.short_span`](../TensorFrontier/EquilateralLink.lean#L43)

```lean
∀ {V : Type uD} {G : SimpleGraph V} {x y : TensorFrontier.Angles.Direction G} [inst : Finite V],
  TensorFrontier.Angles.δ x y < Real.pi →
    TensorFrontier.Angles.Span TensorFrontier.Angles.facing x y (TensorFrontier.Angles.δ x y)
```

117 local declarations including the result. No tracked external theorem.

<a id="section-arraytensor"></a>

## ArrayTensor

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`ArrayTensor.power_add_rank`](#theorem-arraytensor.power_add_rank) | theorem | Mathlib only | [PowerLimit.lean#L19](../TensorFrontier/PowerLimit.lean#L19) |
| [`ArrayTensor.tendsto_log_rank`](#theorem-arraytensor.tendsto_log_rank) | theorem | Mathlib only | [PowerLimit.lean#L72](../TensorFrontier/PowerLimit.lean#L72) |
| [`ArrayTensor.tendsto_rank_root`](#theorem-arraytensor.tendsto_rank_root) | theorem | Mathlib only | [PowerLimit.lean#L100](../TensorFrontier/PowerLimit.lean#L100) |

<a id="theorem-arraytensor.power_add_rank"></a>

### [`ArrayTensor.power_add_rank`](../TensorFrontier/PowerLimit.lean#L19)

```lean
∀ {F : Type u_1} [inst : Field F] {V : Type} [inst_1 : Fintype V] {X : V → Type} {s t a b : ℕ}
  (T : TensorFrontier.ArrayTensor F X),
  (T.power s).RankLE a → (T.power t).RankLE b → (T.power (s + t)).RankLE (a * b)
```

4 local declarations including the result. No tracked external theorem.

<a id="theorem-arraytensor.tendsto_log_rank"></a>

### [`ArrayTensor.tendsto_log_rank`](../TensorFrontier/PowerLimit.lean#L72)

```lean
∀ {F : Type u_1} [inst : Field F] {V : Type} [inst_1 : Fintype V] {X : V → Type}
  [inst_2 : Nonempty V] [inst_3 : (i : V) → Fintype (X i)] [inst_4 : ∀ (i : V), Nonempty (X i)]
  (T : TensorFrontier.ArrayTensor F X),
  (∃ x, T x ≠ 0) →
    ∀ {b : ℕ},
      2 ≤ b →
        Filter.Tendsto (fun s => Real.logb ↑b ↑(T.power s).cpRank / ↑s) Filter.atTop
          (nhds (T.exponent b))
```

18 local declarations including the result. No tracked external theorem.

<a id="theorem-arraytensor.tendsto_rank_root"></a>

### [`ArrayTensor.tendsto_rank_root`](../TensorFrontier/PowerLimit.lean#L100)

```lean
∀ {F : Type u_1} [inst : Field F] {V : Type} [inst_1 : Fintype V] {X : V → Type}
  [inst_2 : Nonempty V] [inst_3 : (i : V) → Fintype (X i)] [inst_4 : ∀ (i : V), Nonempty (X i)]
  (T : TensorFrontier.ArrayTensor F X),
  (∃ x, T x ≠ 0) →
    ∀ {b : ℕ},
      2 ≤ b →
        Filter.Tendsto (fun s => ↑(T.power s).cpRank ^ (1 / ↑s)) Filter.atTop
          (nhds (↑b ^ T.exponent b))
```

19 local declarations including the result. No tracked external theorem.

<a id="section-build"></a>

## Build

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Build.asModel`](#theorem-build.asmodel) | theorem | Core | [ModelComparison.lean#L63](../TensorFrontier/ModelComparison.lean#L63) |

<a id="theorem-build.asmodel"></a>

### [`Build.asModel`](../TensorFrontier/ModelComparison.lean#L63)

```lean
∀ {F σ : Type} [inst : Field F] {s : ℕ} {p : MvPolynomial σ F},
  TensorFrontier.Build TensorFrontier.Model.formula ∅ s p →
    ∀ (m : TensorFrontier.Model), TensorFrontier.Build m ∅ s p
```

28 local declarations including the result. No tracked external theorem.

<a id="section-clique"></a>

## Clique

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Clique.Lower.exact`](#theorem-clique.lower.exact) | theorem | Core | [CliqueLower.lean#L28](../TensorFrontier/CliqueLower.lean#L28) |
| [`Clique.by_degree`](#theorem-clique.by_degree) | theorem | Core | [Clique.lean#L100](../TensorFrontier/Clique.lean#L100) |
| [`Clique.family_value`](#theorem-clique.family_value) | theorem | Core | [CliqueEval.lean#L36](../TensorFrontier/CliqueEval.lean#L36) |
| [`Clique.lower_of_graph`](#theorem-clique.lower_of_graph) | theorem | Core | [CliqueLower.lean#L64](../TensorFrontier/CliqueLower.lean#L64) |
| [`Clique.member`](#theorem-clique.member) | theorem | Core | [CliqueEval.lean#L43](../TensorFrontier/CliqueEval.lean#L43) |
| [`Clique.member_deg`](#theorem-clique.member_deg) | theorem | Core | [CliqueEval.lean#L46](../TensorFrontier/CliqueEval.lean#L46) |
| [`Clique.no_border_FPT`](#theorem-clique.no_border_fpt) | theorem | Core | [Separation.lean#L19](../TensorFrontier/Separation.lean#L19) |
| [`Clique.not_mem`](#theorem-clique.not_mem) | theorem | Core | [Separation.lean#L29](../TensorFrontier/Separation.lean#L29) |
| [`Clique.projection_eq`](#theorem-clique.projection_eq) | theorem | Core | [CliqueProjection.lean#L57](../TensorFrontier/CliqueProjection.lean#L57) |
| [`Clique.slopes`](#theorem-clique.slopes) | theorem | Core | [CliqueLower.lean#L78](../TensorFrontier/CliqueLower.lean#L78) |
| [`Clique.strict`](#theorem-clique.strict) | theorem | Core | [Separation.lean#L37](../TensorFrontier/Separation.lean#L37) |
| [`Clique.strict_deg`](#theorem-clique.strict_deg) | theorem | Core | [Separation.lean#L40](../TensorFrontier/Separation.lean#L40) |
| [`Clique.verifier_tree`](#theorem-clique.verifier_tree) | theorem | Core | [CliqueTree.lean#L44](../TensorFrontier/CliqueTree.lean#L44) |

<a id="theorem-clique.lower.exact"></a>

### [`Clique.Lower.exact`](../TensorFrontier/CliqueLower.lean#L28)

```lean
∀ {F : Type} [inst : Field F] {k b : ℕ} {m : TensorFrontier.Model},
  TensorFrontier.Clique.Lower F m k b →
    ∃ N, ∀ n ≥ N, ¬m.computes (n ^ b) (TensorFrontier.Clique.poly F n k)
```

20 local declarations including the result. External theorems [E029](DEPENDENCIES.md#e029) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095)

<a id="theorem-clique.by_degree"></a>

### [`Clique.by_degree`](../TensorFrontier/Clique.lean#L100)

```lean
∀ (F : Type) [inst : Field F] (n k : ℕ),
  (MvPolynomial.homogeneousComponent (TensorFrontier.Clique.deg k))
      (TensorFrontier.Clique.allSizes F n) =
    TensorFrontier.Clique.poly F n k
```

24 local declarations including the result. No tracked external theorem.

<a id="theorem-clique.family_value"></a>

### [`Clique.family_value`](../TensorFrontier/CliqueEval.lean#L36)

```lean
∀ (F : Type) [inst : Field F] (n k : ℕ),
  (TensorFrontier.Clique.family F).value n k = TensorFrontier.Clique.poly F n k
```

64 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024)

<a id="theorem-clique.lower_of_graph"></a>

### [`Clique.lower_of_graph`](../TensorFrontier/CliqueLower.lean#L64)

```lean
∀ {F : Type} [inst : Field F] {a b : ℕ} {m : TensorFrontier.Model}
  {G : OAI.Hierarchy.IncidenceGraph},
  (∀ (v : G.V), G.degree v ≤ a) →
    TensorFrontier.State.Hard F m G ((a + 2) * (2 * b + 1)) →
      TensorFrontier.Clique.Lower F m (Fintype.card G.V) b
```

86 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E030](DEPENDENCIES.md#e030) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E073](DEPENDENCIES.md#e073) [E075](DEPENDENCIES.md#e075)

<a id="theorem-clique.member"></a>

### [`Clique.member`](../TensorFrontier/CliqueEval.lean#L43)

```lean
∀ (F : Type) [inst : Field F], TensorFrontier.Clique.family F ∈ TensorFrontier.Param.VW F 1
```

59 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E027](DEPENDENCIES.md#e027)

<a id="theorem-clique.member_deg"></a>

### [`Clique.member_deg`](../TensorFrontier/CliqueEval.lean#L46)

```lean
∀ (F : Type) [inst : Field F], TensorFrontier.Clique.family F ∈ TensorFrontier.Param.VWdeg F 1
```

90 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E027](DEPENDENCIES.md#e027)

<a id="theorem-clique.no_border_fpt"></a>

### [`Clique.no_border_FPT`](../TensorFrontier/Separation.lean#L19)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model) (f p : ℕ → ℕ),
      OAI.Computability.VPVNP.PolynomiallyBounded p →
        ∃ k N,
          ∀ n ≥ N,
            ¬m.border (TensorFrontier.Clique.deg k) (f k * p n) (TensorFrontier.Clique.poly F n k)
```

228 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-clique.not_mem"></a>

### [`Clique.not_mem`](../TensorFrontier/Separation.lean#L29)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F → TensorFrontier.Clique.family F ∉ TensorFrontier.Param.VFPT F
```

289 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-clique.projection_eq"></a>

### [`Clique.projection_eq`](../TensorFrontier/CliqueProjection.lean#L57)

```lean
∀ {F : Type} [inst : Field F] {n q : ℕ} {G : OAI.Hierarchy.IncidenceGraph}
  (f : G.TableVar q ↪ Fin n) (w : Finset (Fin n) → F),
  (MvPolynomial.aeval (TensorFrontier.Clique.projection F f))
      (TensorFrontier.Clique.weighted (Fintype.card G.V) w) =
    TensorFrontier.State.tableSum G (w ∘ TensorFrontier.Clique.display f)
```

35 local declarations including the result. No tracked external theorem.

<a id="theorem-clique.slopes"></a>

### [`Clique.slopes`](../TensorFrontier/CliqueLower.lean#L78)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model) (b : ℕ), ∃ k, TensorFrontier.Clique.Lower F m k b
```

219 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-clique.strict"></a>

### [`Clique.strict`](../TensorFrontier/Separation.lean#L37)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F → TensorFrontier.Param.VFPT F ⊂ TensorFrontier.Param.VW F 1
```

305 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E027](DEPENDENCIES.md#e027) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-clique.strict_deg"></a>

### [`Clique.strict_deg`](../TensorFrontier/Separation.lean#L40)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F → TensorFrontier.Param.VFPTdeg F ⊂ TensorFrontier.Param.VWdeg F 1
```

319 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E027](DEPENDENCIES.md#e027) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-clique.verifier_tree"></a>

### [`Clique.verifier_tree`](../TensorFrontier/CliqueTree.lean#L44)

```lean
∀ (F : Type) [inst : Field F] (n : ℕ),
  TensorFrontier.Param.Expr F (TensorFrontier.Clique.Inputs n) 1 5 (TensorFrontier.Clique.nodes n)
    (TensorFrontier.Clique.verifier F n)
```

21 local declarations including the result. No tracked external theorem.

<a id="section-comparisonspace"></a>

## ComparisonSpace

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`ComparisonSpace.cat0`](#theorem-comparisonspace.cat0) | theorem | Mathlib only | [ComparisonSpace.lean#L133](../TensorFrontier/ComparisonSpace.lean#L133) |

<a id="theorem-comparisonspace.cat0"></a>

### [`ComparisonSpace.cat0`](../TensorFrontier/ComparisonSpace.lean#L133)

```lean
∀ {X : Type u_1} (S : TensorFrontier.ComparisonSpace X), TensorFrontier.CAT0 X
```

21 local declarations including the result. No tracked external theorem.

<a id="section-counting"></a>

## Counting

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Counting.BijectiveGame.indist`](#theorem-counting.bijectivegame.indist) | theorem | Mathlib only | [CountingMoves.lean#L71](../TensorFrontier/CountingMoves.lean#L71) |
| [`Counting.Interp.quadratic`](#theorem-counting.interp.quadratic) | theorem | Mathlib only | [RowCost.lean#L38](../TensorFrontier/RowCost.lean#L38) |
| [`Counting.Interp.rigid`](#theorem-counting.interp.rigid) | theorem | Mathlib only | [RowSymmetry.lean#L88](../TensorFrontier/RowSymmetry.lean#L88) |
| [`Counting.Interp.wire_count`](#theorem-counting.interp.wire_count) | theorem | Mathlib only | [RowCost.lean#L32](../TensorFrontier/RowCost.lean#L32) |
| [`Counting.Network.orbit_size`](#theorem-counting.network.orbit_size) | theorem | Mathlib only | [RowNetwork.lean#L81](../TensorFrontier/RowNetwork.lean#L81) |
| [`Counting.Network.rigid_of_distinct`](#theorem-counting.network.rigid_of_distinct) | theorem | Mathlib only | [RowNetwork.lean#L54](../TensorFrontier/RowNetwork.lean#L54) |
| [`Counting.Play.Replies.injections`](#theorem-counting.play.replies.injections) | theorem | Mathlib only | [ProfileInjections.lean#L21](../TensorFrontier/ProfileInjections.lean#L21) |
| [`Counting.all_three`](#theorem-counting.all_three) | theorem | Core | [RowCounterexample.lean#L52](../TensorFrontier/RowCounterexample.lean#L52) |
| [`Counting.counterexample`](#theorem-counting.counterexample) | theorem | Mathlib only | [LogicalCover.lean#L114](../TensorFrontier/LogicalCover.lean#L114) |
| [`Counting.eval_formal`](#theorem-counting.eval_formal) | theorem | Mathlib only | [SubgraphRows.lean#L28](../TensorFrontier/SubgraphRows.lean#L28) |
| [`Counting.formal_empty`](#theorem-counting.formal_empty) | theorem | Mathlib only | [RowExpansion.lean#L51](../TensorFrontier/RowExpansion.lean#L51) |
| [`Counting.formula_half`](#theorem-counting.formula_half) | theorem | Core | [RowFormula.lean#L45](../TensorFrontier/RowFormula.lean#L45) |
| [`Counting.interpolate_half`](#theorem-counting.interpolate_half) | theorem | Mathlib only | [RowInterpolation.lean#L24](../TensorFrontier/RowInterpolation.lean#L24) |
| [`Counting.multiplicity`](#theorem-counting.multiplicity) | theorem | Mathlib only | [SubgraphRows.lean#L84](../TensorFrontier/SubgraphRows.lean#L84) |
| [`Counting.normal_half`](#theorem-counting.normal_half) | theorem | Mathlib only | [RowExpansion.lean#L38](../TensorFrontier/RowExpansion.lean#L38) |
| [`Counting.not_conjecture_7_7`](#theorem-counting.not_conjecture_7_7) | theorem | Mathlib only | [LogicalCover.lean#L124](../TensorFrontier/LogicalCover.lean#L124) |
| [`Counting.symmetric_half`](#theorem-counting.symmetric_half) | theorem | Core | [RowCounterexample.lean#L39](../TensorFrontier/RowCounterexample.lean#L39) |

<a id="theorem-counting.bijectivegame.indist"></a>

### [`Counting.BijectiveGame.indist`](../TensorFrontier/CountingMoves.lean#L71)

```lean
∀ {d n m : ℕ} {X Y : TensorFrontier.Counting.Table n m}
  {R : TensorFrontier.Counting.Env d n m → TensorFrontier.Counting.Env d n m → Prop},
  TensorFrontier.Counting.BijectiveGame X Y R →
    (R (fun x => none) fun x => none) → TensorFrontier.Counting.Indist d X Y
```

38 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.interp.quadratic"></a>

### [`Counting.Interp.quadratic`](../TensorFrontier/RowCost.lean#L38)

```lean
∀ {n : ℕ} {S : Finset ℚ},
  S.card = n + 1 →
    ∀ (m : ℕ) (c : ℚ → ℚ) (hs : S.Nonempty),
      (TensorFrontier.Counting.Interp.network n m hs c).size ≤
        TensorFrontier.Counting.symmetricBudget n m
```

71 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.interp.rigid"></a>

### [`Counting.Interp.rigid`](../TensorFrontier/RowSymmetry.lean#L88)

```lean
∀ {n m : ℕ} {S : Finset ℚ},
  0 < n →
    0 < m →
      ∀ (hs : S.Nonempty) (c : ℚ → ℚ), (TensorFrontier.Counting.Interp.network n m hs c).Rigid
```

85 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.interp.wire_count"></a>

### [`Counting.Interp.wire_count`](../TensorFrontier/RowCost.lean#L32)

```lean
∀ {n : ℕ} {S : Finset ℚ},
  S.card = n + 1 →
    ∀ (m : ℕ) (c : ℚ → ℚ) (hs : S.Nonempty),
      (TensorFrontier.Counting.Interp.network n m hs c).wires = n * m + 5 * n ^ 2 + 8 * n + 3
```

64 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.network.orbit_size"></a>

### [`Counting.Network.orbit_size`](../TensorFrontier/RowNetwork.lean#L81)

```lean
∀ {n m : ℕ} {G : Type} (D : TensorFrontier.Counting.Network n m G) [inst : Fintype G],
  D.Rigid → D.OrbitLE D.size
```

19 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.network.rigid_of_distinct"></a>

### [`Counting.Network.rigid_of_distinct`](../TensorFrontier/RowNetwork.lean#L54)

```lean
∀ {n m : ℕ} {G : Type} (D : TensorFrontier.Counting.Network n m G),
  D.Distinct → (∀ (π : TensorFrontier.Counting.Moves n m), ∃ e, D.Extends π e) → D.Rigid
```

18 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.play.replies.injections"></a>

### [`Counting.Play.Replies.injections`](../TensorFrontier/ProfileInjections.lean#L21)

```lean
∀ {A : Type} {d n m : ℕ} {X Y : TensorFrontier.Counting.Table n m} {S : Finset (Fin d)}
  {e f : TensorFrontier.Counting.Env d n m} {v : A → TensorFrontier.Counting.Point n m}
  [Fintype A],
  TensorFrontier.Counting.Play.Replies d X Y v →
    Function.Injective v →
      ∀ (I : Type) [inst : Fintype I],
        TensorFrontier.Counting.Play.Same S X Y e f →
          S.card + Fintype.card I ≤ d →
            ∃ u,
              ∀ (x : I ↪ A),
                ∃ T e' f',
                  TensorFrontier.Counting.Play.Same T X Y e' f' ∧
                    T.card ≤ S.card + Fintype.card I ∧
                      TensorFrontier.Counting.Play.Extends S e f T e' f' ∧
                        TensorFrontier.Counting.Play.Records T e' f' v ⇑x ⇑(u x)
```

51 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.all_three"></a>

### [`Counting.all_three`](../TensorFrontier/RowCounterexample.lean#L52)

```lean
∃ F,
  (∀ (n m : ℕ), TensorFrontier.Counting.WidthLE 2 (TensorFrontier.Counting.subgraph (F n m))) ∧
    (∀ (n m : ℕ),
        TensorFrontier.Counting.SymmetricLE (TensorFrontier.Counting.symmetricBudget n m)
          (TensorFrontier.Counting.formal (F n m))) ∧
      (∀ (n m : ℕ),
          TensorFrontier.Model.formula.computes (2 + 3 * TensorFrontier.Counting.budget n m)
            (TensorFrontier.Counting.formal (F n m))) ∧
        (∀ (n m : ℕ) (a : TensorFrontier.Counting.Table n m),
            (MvPolynomial.eval (Function.uncurry a)) (TensorFrontier.Counting.formal (F n m)) =
              TensorFrontier.Counting.subgraph (F n m) a) ∧
          ¬∃ b, ∀ (n m : ℕ), TensorFrontier.Counting.LogicalCoverLE b (F n m)
```

308 local declarations including the result. External theorems [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046)

<a id="theorem-counting.counterexample"></a>

### [`Counting.counterexample`](../TensorFrontier/LogicalCover.lean#L114)

```lean
∃ F,
  (∀ (n m : ℕ), TensorFrontier.Counting.WidthLE 2 (TensorFrontier.Counting.subgraph (F n m))) ∧
    ¬∃ b, ∀ (n m : ℕ), TensorFrontier.Counting.LogicalCoverLE b (F n m)
```

64 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.eval_formal"></a>

### [`Counting.eval_formal`](../TensorFrontier/SubgraphRows.lean#L28)

```lean
∀ {n m : ℕ} (G : TensorFrontier.Counting.Graph n m) (a : TensorFrontier.Counting.Table n m),
  (MvPolynomial.eval (Function.uncurry a)) (TensorFrontier.Counting.formal G) =
    TensorFrontier.Counting.subgraph G a
```

8 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.formal_empty"></a>

### [`Counting.formal_empty`](../TensorFrontier/RowExpansion.lean#L51)

```lean
∀ {n m : ℕ} (G : TensorFrontier.Counting.Graph n m),
  n = 0 ∨ m = 0 → TensorFrontier.Counting.formal G = 1
```

12 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.formula_half"></a>

### [`Counting.formula_half`](../TensorFrontier/RowFormula.lean#L45)

```lean
∀ (n m : ℕ),
  TensorFrontier.Model.formula.computes (2 + 3 * TensorFrontier.Counting.budget n m)
    (TensorFrontier.Counting.formal (TensorFrontier.Counting.half n m))
```

137 local declarations including the result. External theorems [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046)

<a id="theorem-counting.interpolate_half"></a>

### [`Counting.interpolate_half`](../TensorFrontier/RowInterpolation.lean#L24)

```lean
∀ {m : ℕ} (n : ℕ),
  0 < m →
    ∃ S c,
      S.card = n + 1 ∧
        TensorFrontier.Counting.formal (TensorFrontier.Counting.half n m) =
          TensorFrontier.Counting.comb n m S c
```

40 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.multiplicity"></a>

### [`Counting.multiplicity`](../TensorFrontier/SubgraphRows.lean#L84)

```lean
∀ {n m : ℕ},
  0 < m →
    ∀ (A : Finset (Fin n)),
      A.card = n / 2 →
        {p | TensorFrontier.Counting.selection p = A}.card =
          TensorFrontier.Counting.autOrder (TensorFrontier.Counting.half n m)
```

17 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.normal_half"></a>

### [`Counting.normal_half`](../TensorFrontier/RowExpansion.lean#L38)

```lean
∀ {m : ℕ} (n : ℕ),
  0 < m →
    TensorFrontier.Counting.formal (TensorFrontier.Counting.half n m) =
      ∑ A ∈ Finset.powersetCard (n / 2) Finset.univ, TensorFrontier.Counting.block A m
```

31 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.not_conjecture_7_7"></a>

### [`Counting.not_conjecture_7_7`](../TensorFrontier/LogicalCover.lean#L124)

```lean
¬∀ (F : (n m : ℕ) → TensorFrontier.Counting.Graph n m),
    (∃ k,
        ∀ (n m : ℕ),
          TensorFrontier.Counting.WidthLE k (TensorFrontier.Counting.subgraph (F n m))) →
      ∃ b, ∀ (n m : ℕ), TensorFrontier.Counting.LogicalCoverLE b (F n m)
```

65 local declarations including the result. No tracked external theorem.

<a id="theorem-counting.symmetric_half"></a>

### [`Counting.symmetric_half`](../TensorFrontier/RowCounterexample.lean#L39)

```lean
∀ (n m : ℕ),
  TensorFrontier.Counting.SymmetricLE (TensorFrontier.Counting.symmetricBudget n m)
    (TensorFrontier.Counting.formal (TensorFrontier.Counting.half n m))
```

153 local declarations including the result. No tracked external theorem.

<a id="section-cubic"></a>

## Cubic

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Cubic.Girth.Branch.budget`](#theorem-cubic.girth.branch.budget) | theorem | Mathlib only | [RouteBudget.lean#L79](../TensorFrontier/RouteBudget.lean#L79) |
| [`Cubic.Girth.Large.egirth`](#theorem-cubic.girth.large.egirth) | theorem | Mathlib only | [NetworkGirth.lean#L18](../TensorFrontier/NetworkGirth.lean#L18) |
| [`Cubic.Girth.Plug.Rising.spread`](#theorem-cubic.girth.plug.rising.spread) | theorem | Mathlib only | [HeightBound.lean#L21](../TensorFrontier/HeightBound.lean#L21) |
| [`Cubic.Girth.Plug.route`](#theorem-cubic.girth.plug.route) | theorem | Mathlib only | [PlugCost.lean#L94](../TensorFrontier/PlugCost.lean#L94) |
| [`Cubic.Girth.Plug.via_matching`](#theorem-cubic.girth.plug.via_matching) | theorem | Mathlib only | [PlugCost.lean#L67](../TensorFrontier/PlugCost.lean#L67) |
| [`Cubic.Girth.Words.rising`](#theorem-cubic.girth.words.rising) | theorem | Mathlib only | [RisingGraph.lean#L82](../TensorFrontier/RisingGraph.lean#L82) |
| [`Cubic.Girth.Words.simple`](#theorem-cubic.girth.words.simple) | theorem | Mathlib only | [RisingGraph.lean#L77](../TensorFrontier/RisingGraph.lean#L77) |
| [`Cubic.Girth.cat_eq`](#theorem-cubic.girth.cat_eq) | theorem | Mathlib only | [PlugCut.lean#L77](../TensorFrontier/PlugCut.lean#L77) |
| [`Cubic.Girth.construction`](#theorem-cubic.girth.construction) | theorem | Core | [PlugGap.lean#L92](../TensorFrontier/PlugGap.lean#L92) |
| [`Cubic.Girth.cut_eq`](#theorem-cubic.girth.cut_eq) | theorem | Mathlib only | [PlugCut.lean#L74](../TensorFrontier/PlugCut.lean#L74) |
| [`Cubic.Girth.dimension`](#theorem-cubic.girth.dimension) | theorem | Core | [PlugRanks.lean#L80](../TensorFrontier/PlugRanks.lean#L80) |
| [`Cubic.Girth.estimate`](#theorem-cubic.girth.estimate) | theorem | Core | [PlugGap.lean#L39](../TensorFrontier/PlugGap.lean#L39) |
| [`Cubic.Girth.exact_value`](#theorem-cubic.girth.exact_value) | theorem | Core | [PlugGap.lean#L76](../TensorFrontier/PlugGap.lean#L76) |
| [`Cubic.Girth.exponents`](#theorem-cubic.girth.exponents) | theorem | Core | [PlugRanks.lean#L70](../TensorFrontier/PlugRanks.lean#L70) |
| [`Cubic.Girth.gap`](#theorem-cubic.girth.gap) | theorem | Core | [PlugGap.lean#L103](../TensorFrontier/PlugGap.lean#L103) |
| [`Cubic.Girth.high`](#theorem-cubic.girth.high) | theorem | Mathlib only | [PlugGirth.lean#L115](../TensorFrontier/PlugGirth.lean#L115) |
| [`Cubic.Girth.lifted`](#theorem-cubic.girth.lifted) | theorem | Mathlib only | [PlugCut.lean#L60](../TensorFrontier/PlugCut.lean#L60) |
| [`Cubic.Girth.one_query`](#theorem-cubic.girth.one_query) | theorem | Mathlib only | [PlugSimple.lean#L70](../TensorFrontier/PlugSimple.lean#L70) |
| [`Cubic.Girth.positive`](#theorem-cubic.girth.positive) | theorem | Core | [PlugGap.lean#L32](../TensorFrontier/PlugGap.lean#L32) |
| [`Cubic.Girth.ptolemy_eq`](#theorem-cubic.girth.ptolemy_eq) | theorem | Mathlib only | [PlugCut.lean#L80](../TensorFrontier/PlugCut.lean#L80) |
| [`Cubic.Girth.upper`](#theorem-cubic.girth.upper) | theorem | Mathlib only | [PlugUpper.lean#L69](../TensorFrontier/PlugUpper.lean#L69) |
| [`Cubic.Girth.within`](#theorem-cubic.girth.within) | theorem | Core | [PlugRanks.lean#L59](../TensorFrontier/PlugRanks.lean#L59) |
| [`Cubic.Hardness.Additive.amplify`](#theorem-cubic.hardness.additive.amplify) | theorem | Core | [CutCopies.lean#L85](../TensorFrontier/CutCopies.lean#L85) |
| [`Cubic.Hardness.Additive.any_additive_error`](#theorem-cubic.hardness.additive.any_additive_error) | theorem | Core | [AbsoluteError.lean#L21](../TensorFrontier/AbsoluteError.lean#L21) |
| [`Cubic.Hardness.Additive.copies_amount`](#theorem-cubic.hardness.additive.copies_amount) | theorem | Core | [CutCopies.lean#L54](../TensorFrontier/CutCopies.lean#L54) |
| [`Cubic.Hardness.Additive.girth_reduction`](#theorem-cubic.hardness.additive.girth_reduction) | theorem | Core | [AdditiveGap.lean#L86](../TensorFrontier/AdditiveGap.lean#L86) |
| [`Cubic.Hardness.Additive.rational_comparison`](#theorem-cubic.hardness.additive.rational_comparison) | theorem | Core | [AbsoluteError.lean#L17](../TensorFrontier/AbsoluteError.lean#L17) |
| [`Cubic.Hardness.Additive.room`](#theorem-cubic.hardness.additive.room) | theorem | Core | [CutCopies.lean#L62](../TensorFrontier/CutCopies.lean#L62) |
| [`Cubic.Hardness.Additive.scale_exists`](#theorem-cubic.hardness.additive.scale_exists) | theorem | Core | [CutCopies.lean#L77](../TensorFrontier/CutCopies.lean#L77) |
| [`Cubic.Hardness.Additive.table_inj`](#theorem-cubic.hardness.additive.table_inj) | theorem | Core | [CopyWords.lean#L19](../TensorFrontier/CopyWords.lean#L19) |
| [`Cubic.Hardness.Additive.transfer`](#theorem-cubic.hardness.additive.transfer) | theorem | Core | [AdditiveGap.lean#L48](../TensorFrontier/AdditiveGap.lean#L48) |
| [`Cubic.Hardness.Additive.transform`](#theorem-cubic.hardness.additive.transform) | theorem | Core | [CopyWords.lean#L32](../TensorFrontier/CopyWords.lean#L32) |
| [`Cubic.Hardness.Additive.triangle_reduction`](#theorem-cubic.hardness.additive.triangle_reduction) | theorem | Core | [AdditiveGap.lean#L65](../TensorFrontier/AdditiveGap.lean#L65) |
| [`Cubic.Hardness.Additive.unique_answer`](#theorem-cubic.hardness.additive.unique_answer) | theorem | Core | [AdditiveGap.lean#L29](../TensorFrontier/AdditiveGap.lean#L29) |
| [`Cubic.Hardness.Machine.eval_pipe`](#theorem-cubic.hardness.machine.eval_pipe) | theorem | Mathlib only | [RunWords.lean#L49](../TensorFrontier/RunWords.lean#L49) |
| [`Cubic.Hardness.Machine.eval_rename`](#theorem-cubic.hardness.machine.eval_rename) | theorem | Mathlib only | [WordMachine.lean#L71](../TensorFrontier/WordMachine.lean#L71) |
| [`Cubic.Hardness.Machine.run_rename`](#theorem-cubic.hardness.machine.run_rename) | theorem | Mathlib only | [WordMachine.lean#L60](../TensorFrontier/WordMachine.lean#L60) |
| [`Cubic.Hardness.NPHard.map`](#theorem-cubic.hardness.nphard.map) | theorem | Mathlib only | [WordMachine.lean#L108](../TensorFrontier/WordMachine.lean#L108) |
| [`Cubic.Hardness.NPHard.post`](#theorem-cubic.hardness.nphard.post) | theorem | Mathlib only | [WordReduction.lean#L20](../TensorFrontier/WordReduction.lean#L20) |
| [`Cubic.Hardness.Paired.bounded`](#theorem-cubic.hardness.paired.bounded) | theorem | Core | [SubcubicGap.lean#L57](../TensorFrontier/SubcubicGap.lean#L57) |
| [`Cubic.Hardness.Paired.deterministic`](#theorem-cubic.hardness.paired.deterministic) | theorem | Core | [SubcubicHardness.lean#L31](../TensorFrontier/SubcubicHardness.lean#L31) |
| [`Cubic.Hardness.Paired.girth_hardness`](#theorem-cubic.hardness.paired.girth_hardness) | theorem | Core | [PairedTarget.lean#L77](../TensorFrontier/PairedTarget.lean#L77) |
| [`Cubic.Hardness.Paired.integral_overhead`](#theorem-cubic.hardness.paired.integral_overhead) | theorem | Core | [SubcubicHardness.lean#L27](../TensorFrontier/SubcubicHardness.lean#L27) |
| [`Cubic.Hardness.Paired.packed_inj`](#theorem-cubic.hardness.paired.packed_inj) | theorem | Core | [DoubleWord.lean#L47](../TensorFrontier/DoubleWord.lean#L47) |
| [`Cubic.Hardness.Paired.rational_error`](#theorem-cubic.hardness.paired.rational_error) | theorem | Core | [SubcubicHardness.lean#L23](../TensorFrontier/SubcubicHardness.lean#L23) |
| [`Cubic.Hardness.Paired.rational_test`](#theorem-cubic.hardness.paired.rational_test) | theorem | Core | [SubcubicHardness.lean#L18](../TensorFrontier/SubcubicHardness.lean#L18) |
| [`Cubic.Hardness.Paired.reduction`](#theorem-cubic.hardness.paired.reduction) | theorem | Core | [PairedTarget.lean#L39](../TensorFrontier/PairedTarget.lean#L39) |
| [`Cubic.Hardness.Paired.separate`](#theorem-cubic.hardness.paired.separate) | theorem | Core | [SubcubicGap.lean#L66](../TensorFrontier/SubcubicGap.lean#L66) |
| [`Cubic.Hardness.Paired.source_inj`](#theorem-cubic.hardness.paired.source_inj) | theorem | Core | [DoubleWord.lean#L26](../TensorFrontier/DoubleWord.lean#L26) |
| [`Cubic.Hardness.Paired.source_unique`](#theorem-cubic.hardness.paired.source_unique) | theorem | Core | [SubcubicGap.lean#L26](../TensorFrontier/SubcubicGap.lean#L26) |
| [`Cubic.Hardness.Paired.translate`](#theorem-cubic.hardness.paired.translate) | theorem | Core | [DoubleWord.lean#L82](../TensorFrontier/DoubleWord.lean#L82) |
| [`Cubic.Hardness.Paired.triangle_hardness`](#theorem-cubic.hardness.paired.triangle_hardness) | theorem | Core | [PairedTarget.lean#L59](../TensorFrontier/PairedTarget.lean#L59) |
| [`Cubic.Hardness.Paired.unique`](#theorem-cubic.hardness.paired.unique) | theorem | Core | [PairedTarget.lean#L26](../TensorFrontier/PairedTarget.lean#L26) |
| [`Cubic.Hardness.Poly.rename`](#theorem-cubic.hardness.poly.rename) | theorem | Mathlib only | [WordMachine.lean#L82](../TensorFrontier/WordMachine.lean#L82) |
| [`Cubic.Hardness.RandomHard.map`](#theorem-cubic.hardness.randomhard.map) | theorem | Core | [RandomReduction.lean#L32](../TensorFrontier/RandomReduction.lean#L32) |
| [`Cubic.Hardness.Rows.Rule.quadratic`](#theorem-cubic.hardness.rows.rule.quadratic) | theorem | Mathlib only | [EdgeQuadratic.lean#L52](../TensorFrontier/EdgeQuadratic.lean#L52) |
| [`Cubic.Hardness.Scheme.translate`](#theorem-cubic.hardness.scheme.translate) | theorem | Mathlib only | [PortEncoding.lean#L79](../TensorFrontier/PortEncoding.lean#L79) |
| [`Cubic.Hardness.Sweeper.eval`](#theorem-cubic.hardness.sweeper.eval) | theorem | Mathlib only | [EdgeExecution.lean#L82](../TensorFrontier/EdgeExecution.lean#L82) |
| [`Cubic.Hardness.Tabulate.linear`](#theorem-cubic.hardness.tabulate.linear) | theorem | Mathlib only | [TableProgram.lean#L20](../TensorFrontier/TableProgram.lean#L20) |
| [`Cubic.Hardness.Tabulate.product`](#theorem-cubic.hardness.tabulate.product) | theorem | Mathlib only | [HeaderScale.lean#L59](../TensorFrontier/HeaderScale.lean#L59) |
| [`Cubic.Hardness.any_constant_gap`](#theorem-cubic.hardness.any_constant_gap) | theorem | Core | [FixedGap.lean#L53](../TensorFrontier/FixedGap.lean#L53) |
| [`Cubic.Hardness.block_inj`](#theorem-cubic.hardness.block_inj) | theorem | Mathlib only | [PortEncoding.lean#L31](../TensorFrontier/PortEncoding.lean#L31) |
| [`Cubic.Hardness.count_size`](#theorem-cubic.hardness.count_size) | theorem | Mathlib only | [MatrixWords.lean#L55](../TensorFrontier/MatrixWords.lean#L55) |
| [`Cubic.Hardness.fixed_disjoint`](#theorem-cubic.hardness.fixed_disjoint) | theorem | Core | [TransferRatio.lean#L72](../TensorFrontier/TransferRatio.lean#L72) |
| [`Cubic.Hardness.general_girth_map`](#theorem-cubic.hardness.general_girth_map) | theorem | Core | [FixedGap.lean#L37](../TensorFrontier/FixedGap.lean#L37) |
| [`Cubic.Hardness.general_triangle_map`](#theorem-cubic.hardness.general_triangle_map) | theorem | Core | [FixedGap.lean#L27](../TensorFrontier/FixedGap.lean#L27) |
| [`Cubic.Hardness.girth_hard`](#theorem-cubic.hardness.girth_hard) | theorem | Core | [CubicHardness.lean#L94](../TensorFrontier/CubicHardness.lean#L94) |
| [`Cubic.Hardness.girth_map`](#theorem-cubic.hardness.girth_map) | theorem | Core | [CubicHardness.lean#L70](../TensorFrontier/CubicHardness.lean#L70) |
| [`Cubic.Hardness.girth_random`](#theorem-cubic.hardness.girth_random) | theorem | Core | [RandomReduction.lean#L48](../TensorFrontier/RandomReduction.lean#L48) |
| [`Cubic.Hardness.girth_unique`](#theorem-cubic.hardness.girth_unique) | theorem | Core | [CubicHardness.lean#L39](../TensorFrontier/CubicHardness.lean#L39) |
| [`Cubic.Hardness.large_word`](#theorem-cubic.hardness.large_word) | theorem | Core | [PortSchemes.lean#L48](../TensorFrontier/PortSchemes.lean#L48) |
| [`Cubic.Hardness.low_pos`](#theorem-cubic.hardness.low_pos) | theorem | Mathlib only | [MatrixWords.lean#L30](../TensorFrontier/MatrixWords.lean#L30) |
| [`Cubic.Hardness.matching`](#theorem-cubic.hardness.matching) | theorem | Mathlib only | [PortEncoding.lean#L38](../TensorFrontier/PortEncoding.lean#L38) |
| [`Cubic.Hardness.matrix_inj`](#theorem-cubic.hardness.matrix_inj) | theorem | Mathlib only | [PortEncoding.lean#L25](../TensorFrontier/PortEncoding.lean#L25) |
| [`Cubic.Hardness.preserved`](#theorem-cubic.hardness.preserved) | theorem | Core | [TransferRatio.lean#L40](../TensorFrontier/TransferRatio.lean#L40) |
| [`Cubic.Hardness.recover`](#theorem-cubic.hardness.recover) | theorem | Mathlib only | [MatrixWords.lean#L60](../TensorFrontier/MatrixWords.lean#L60) |
| [`Cubic.Hardness.small_step`](#theorem-cubic.hardness.small_step) | theorem | Core | [TransferRatio.lean#L23](../TensorFrontier/TransferRatio.lean#L23) |
| [`Cubic.Hardness.small_word`](#theorem-cubic.hardness.small_word) | theorem | Core | [PortSchemes.lean#L25](../TensorFrontier/PortSchemes.lean#L25) |
| [`Cubic.Hardness.source_disjoint`](#theorem-cubic.hardness.source_disjoint) | theorem | Core | [CutPromise.lean#L30](../TensorFrontier/CutPromise.lean#L30) |
| [`Cubic.Hardness.target_disjoint`](#theorem-cubic.hardness.target_disjoint) | theorem | Core | [CutPromise.lean#L87](../TensorFrontier/CutPromise.lean#L87) |
| [`Cubic.Hardness.triangle_hard`](#theorem-cubic.hardness.triangle_hard) | theorem | Core | [CubicHardness.lean#L91](../TensorFrontier/CubicHardness.lean#L91) |
| [`Cubic.Hardness.triangle_map`](#theorem-cubic.hardness.triangle_map) | theorem | Core | [CubicHardness.lean#L55](../TensorFrontier/CubicHardness.lean#L55) |
| [`Cubic.Hardness.triangle_random`](#theorem-cubic.hardness.triangle_random) | theorem | Core | [RandomReduction.lean#L45](../TensorFrontier/RandomReduction.lean#L45) |
| [`Cubic.Hardness.triangle_unique`](#theorem-cubic.hardness.triangle_unique) | theorem | Core | [CubicHardness.lean#L36](../TensorFrontier/CubicHardness.lean#L36) |
| [`Cubic.Network.cat_eq`](#theorem-cubic.network.cat_eq) | theorem | Mathlib only | [CubicEquality.lean#L80](../TensorFrontier/CubicEquality.lean#L80) |
| [`Cubic.Network.copies_cut`](#theorem-cubic.network.copies_cut) | theorem | Core | [CutCopies.lean#L37](../TensorFrontier/CutCopies.lean#L37) |
| [`Cubic.Network.copies_value`](#theorem-cubic.network.copies_value) | theorem | Core | [CutCopies.lean#L32](../TensorFrontier/CutCopies.lean#L32) |
| [`Cubic.Network.cut_eq`](#theorem-cubic.network.cut_eq) | theorem | Mathlib only | [CubicEquality.lean#L77](../TensorFrontier/CubicEquality.lean#L77) |
| [`Cubic.Network.dense`](#theorem-cubic.network.dense) | theorem | Mathlib only | [CutDensity.lean#L72](../TensorFrontier/CutDensity.lean#L72) |
| [`Cubic.Network.dimension`](#theorem-cubic.network.dimension) | theorem | Core | [CubicRanks.lean#L41](../TensorFrontier/CubicRanks.lean#L41) |
| [`Cubic.Network.gap`](#theorem-cubic.network.gap) | theorem | Core | [CubicGap.lean#L77](../TensorFrontier/CubicGap.lean#L77) |
| [`Cubic.Network.limit_of_within`](#theorem-cubic.network.limit_of_within) | theorem | Core | [GraphLimits.lean#L43](../TensorFrontier/GraphLimits.lean#L43) |
| [`Cubic.Network.limits`](#theorem-cubic.network.limits) | theorem | Core | [GraphLimits.lean#L64](../TensorFrontier/GraphLimits.lean#L64) |
| [`Cubic.Network.ptolemy_eq`](#theorem-cubic.network.ptolemy_eq) | theorem | Mathlib only | [CubicEquality.lean#L83](../TensorFrontier/CubicEquality.lean#L83) |
| [`Cubic.Network.rank_eq`](#theorem-cubic.network.rank_eq) | theorem | Core | [CubicLower.lean#L56](../TensorFrontier/CubicLower.lean#L56) |
| [`Cubic.Network.rank_exponents`](#theorem-cubic.network.rank_exponents) | theorem | Core | [CubicRanks.lean#L31](../TensorFrontier/CubicRanks.lean#L31) |
| [`Cubic.Network.relative`](#theorem-cubic.network.relative) | theorem | Core | [CubicGap.lean#L58](../TensorFrontier/CubicGap.lean#L58) |
| [`Cubic.Network.simple`](#theorem-cubic.network.simple) | theorem | Mathlib only | [Inflation.lean#L114](../TensorFrontier/Inflation.lean#L114) |
| [`Cubic.Network.three`](#theorem-cubic.network.three) | theorem | Mathlib only | [CubicNetwork.lean#L48](../TensorFrontier/CubicNetwork.lean#L48) |
| [`Cubic.Network.triangle_free`](#theorem-cubic.network.triangle_free) | theorem | Mathlib only | [TriangleFree.lean#L56](../TensorFrontier/TriangleFree.lean#L56) |
| [`Cubic.Parity.Amp.Rim.matching`](#theorem-cubic.parity.amp.rim.matching) | theorem | Mathlib only | [RimExpansion.lean#L50](../TensorFrontier/RimExpansion.lean#L50) |
| [`Cubic.Parity.Amp.amplifier`](#theorem-cubic.parity.amp.amplifier) | theorem | Mathlib only | [Amplifier.lean#L39](../TensorFrontier/Amplifier.lean#L39) |
| [`Cubic.Parity.Amp.ratio`](#theorem-cubic.parity.amp.ratio) | theorem | Mathlib only | [RimRatio.lean#L63](../TensorFrontier/RimRatio.lean#L63) |
| [`Cubic.Parity.Bounded.compile`](#theorem-cubic.parity.bounded.compile) | theorem | Mathlib only | [OccurrenceWord.lean#L56](../TensorFrontier/OccurrenceWord.lean#L56) |
| [`Cubic.Parity.Bounded.lower`](#theorem-cubic.parity.bounded.lower) | theorem | Mathlib only | [OccurrenceScore.lean#L46](../TensorFrontier/OccurrenceScore.lean#L46) |
| [`Cubic.Parity.Bounded.numerical`](#theorem-cubic.parity.bounded.numerical) | theorem | Core | [ParityHardness.lean#L53](../TensorFrontier/ParityHardness.lean#L53) |
| [`Cubic.Parity.Bounded.regularize`](#theorem-cubic.parity.bounded.regularize) | theorem | Core | [OccurrenceGap.lean#L58](../TensorFrontier/OccurrenceGap.lean#L58) |
| [`Cubic.Parity.Bounded.six_checker`](#theorem-cubic.parity.bounded.six_checker) | theorem | Core | [OccurrenceGap.lean#L71](../TensorFrontier/OccurrenceGap.lean#L71) |
| [`Cubic.Parity.Bounded.sound`](#theorem-cubic.parity.bounded.sound) | theorem | Mathlib only | [OccurrenceScore.lean#L51](../TensorFrontier/OccurrenceScore.lean#L51) |
| [`Cubic.Parity.Bounded.sum_scores`](#theorem-cubic.parity.bounded.sum_scores) | theorem | Mathlib only | [OccurrenceScore.lean#L39](../TensorFrontier/OccurrenceScore.lean#L39) |
| [`Cubic.Parity.Form.card_points`](#theorem-cubic.parity.form.card_points) | theorem | Mathlib only | [ParitySystem.lean#L38](../TensorFrontier/ParitySystem.lean#L38) |
| [`Cubic.Parity.Form.maximum`](#theorem-cubic.parity.form.maximum) | theorem | Mathlib only | [ParityMaximum.lean#L44](../TensorFrontier/ParityMaximum.lean#L44) |
| [`Cubic.Parity.Form.translated`](#theorem-cubic.parity.form.translated) | theorem | Mathlib only | [ParityProgram.lean#L48](../TensorFrontier/ParityProgram.lean#L48) |
| [`Cubic.Parity.Projection.BoundedCover.accuracy`](#theorem-cubic.parity.projection.boundedcover.accuracy) | theorem | Core | [CoverAccuracy.lean#L31](../TensorFrontier/CoverAccuracy.lean#L31) |
| [`Cubic.Parity.Projection.BoundedCover.additive`](#theorem-cubic.parity.projection.boundedcover.additive) | theorem | Core | [CoverAccuracy.lean#L37](../TensorFrontier/CoverAccuracy.lean#L37) |
| [`Cubic.Parity.Projection.BoundedCover.numerical`](#theorem-cubic.parity.projection.boundedcover.numerical) | theorem | Core | [CoverAccuracy.lean#L26](../TensorFrontier/CoverAccuracy.lean#L26) |
| [`Cubic.Parity.Projection.EdgeList.Ports.bijective`](#theorem-cubic.parity.projection.edgelist.ports.bijective) | theorem | Mathlib only | [EdgePorts.lean#L78](../TensorFrontier/EdgePorts.lean#L78) |
| [`Cubic.Parity.Projection.EdgeList.Source`](#theorem-cubic.parity.projection.edgelist.source) | construction | Mathlib only | [EdgeSource.lean#L64](../TensorFrontier/EdgeSource.lean#L64) |
| [`Cubic.Parity.Projection.EdgeList.Source.accuracy`](#theorem-cubic.parity.projection.edgelist.source.accuracy) | theorem | Core | [EdgeAccuracy.lean#L22](../TensorFrontier/EdgeAccuracy.lean#L22) |
| [`Cubic.Parity.Projection.EdgeList.Source.additive`](#theorem-cubic.parity.projection.edgelist.source.additive) | theorem | Core | [EdgeAccuracy.lean#L28](../TensorFrontier/EdgeAccuracy.lean#L28) |
| [`Cubic.Parity.Projection.EdgeList.Source.bounded`](#theorem-cubic.parity.projection.edgelist.source.bounded) | theorem | Mathlib only | [EdgeBridge.lean#L57](../TensorFrontier/EdgeBridge.lean#L57) |
| [`Cubic.Parity.Projection.EdgeList.Source.numerical`](#theorem-cubic.parity.projection.edgelist.source.numerical) | theorem | Core | [EdgeAccuracy.lean#L17](../TensorFrontier/EdgeAccuracy.lean#L17) |
| [`Cubic.Parity.Projection.EdgeList.annotation_time`](#theorem-cubic.parity.projection.edgelist.annotation_time) | theorem | Mathlib only | [EdgeAnnotate.lean#L74](../TensorFrontier/EdgeAnnotate.lean#L74) |
| [`Cubic.Parity.Projection.EdgeList.correct`](#theorem-cubic.parity.projection.edgelist.correct) | theorem | Mathlib only | [EdgeInterpretation.lean#L43](../TensorFrontier/EdgeInterpretation.lean#L43) |
| [`Cubic.Parity.Projection.EdgeList.correct_view`](#theorem-cubic.parity.projection.edgelist.correct_view) | theorem | Mathlib only | [EdgeConvert.lean#L39](../TensorFrontier/EdgeConvert.lean#L39) |
| [`Cubic.Parity.Projection.EdgeList.disjoint`](#theorem-cubic.parity.projection.edgelist.disjoint) | theorem | Mathlib only | [EdgeBridge.lean#L53](../TensorFrontier/EdgeBridge.lean#L53) |
| [`Cubic.Parity.Projection.EdgeList.fixed_hard`](#theorem-cubic.parity.projection.edgelist.fixed_hard) | theorem | Mathlib only | [EdgeAlphabet.lean#L72](../TensorFrontier/EdgeAlphabet.lean#L72) |
| [`Cubic.Parity.Projection.EdgeList.problem`](#theorem-cubic.parity.projection.edgelist.problem) | construction | Mathlib only | [EdgeSource.lean#L60](../TensorFrontier/EdgeSource.lean#L60) |
| [`Cubic.Parity.Projection.EdgeList.table_time`](#theorem-cubic.parity.projection.edgelist.table_time) | theorem | Mathlib only | [EdgeConvert.lean#L78](../TensorFrontier/EdgeConvert.lean#L78) |
| [`Cubic.Parity.Projection.Game.completeness`](#theorem-cubic.parity.projection.game.completeness) | theorem | Mathlib only | [ProjectionGame.lean#L45](../TensorFrontier/ProjectionGame.lean#L45) |
| [`Cubic.Parity.Projection.Game.expand_time`](#theorem-cubic.parity.projection.game.expand_time) | theorem | Mathlib only | [GameExpansion.lean#L35](../TensorFrontier/GameExpansion.lean#L35) |
| [`Cubic.Parity.Projection.Game.incompatible`](#theorem-cubic.parity.projection.game.incompatible) | theorem | Mathlib only | [GameValidity.lean#L46](../TensorFrontier/GameValidity.lean#L46) |
| [`Cubic.Parity.Projection.Game.perfect_fraction`](#theorem-cubic.parity.projection.game.perfect_fraction) | theorem | Mathlib only | [ProjectionWord.lean#L26](../TensorFrontier/ProjectionWord.lean#L26) |
| [`Cubic.Parity.Projection.Game.recover_view`](#theorem-cubic.parity.projection.game.recover_view) | theorem | Mathlib only | [RecoverGame.lean#L57](../TensorFrontier/RecoverGame.lean#L57) |
| [`Cubic.Parity.Projection.Game.small_fraction`](#theorem-cubic.parity.projection.game.small_fraction) | theorem | Mathlib only | [ProjectionWord.lean#L32](../TensorFrontier/ProjectionWord.lean#L32) |
| [`Cubic.Parity.Projection.Game.soundness`](#theorem-cubic.parity.projection.game.soundness) | theorem | Mathlib only | [ProjectionGame.lean#L54](../TensorFrontier/ProjectionGame.lean#L54) |
| [`Cubic.Parity.Projection.Game.translate`](#theorem-cubic.parity.projection.game.translate) | theorem | Mathlib only | [ProjectionWord.lean#L17](../TensorFrontier/ProjectionWord.lean#L17) |
| [`Cubic.Parity.Projection.accuracy`](#theorem-cubic.parity.projection.accuracy) | theorem | Core | [ProjectionAccuracy.lean#L53](../TensorFrontier/ProjectionAccuracy.lean#L53) |
| [`Cubic.Parity.Projection.additive`](#theorem-cubic.parity.projection.additive) | theorem | Core | [ProjectionAccuracy.lean#L65](../TensorFrontier/ProjectionAccuracy.lean#L65) |
| [`Cubic.Parity.Projection.bias`](#theorem-cubic.parity.projection.bias) | theorem | Mathlib only | [QueryBias.lean#L54](../TensorFrontier/QueryBias.lean#L54) |
| [`Cubic.Parity.Projection.cover_unique`](#theorem-cubic.parity.projection.cover_unique) | theorem | Mathlib only | [PlainCover.lean#L64](../TensorFrontier/PlainCover.lean#L64) |
| [`Cubic.Parity.Projection.inversion`](#theorem-cubic.parity.projection.inversion) | theorem | Mathlib only | [WalshTable.lean#L17](../TensorFrontier/WalshTable.lean#L17) |
| [`Cubic.Parity.Projection.numerical`](#theorem-cubic.parity.projection.numerical) | theorem | Core | [ProjectionGap.lean#L71](../TensorFrontier/ProjectionGap.lean#L71) |
| [`Cubic.Parity.Projection.padding`](#theorem-cubic.parity.projection.padding) | theorem | Core | [CoverAccuracy.lean#L18](../TensorFrontier/CoverAccuracy.lean#L18) |
| [`Cubic.Parity.Projection.parity`](#theorem-cubic.parity.projection.parity) | theorem | Core | [ProjectionGap.lean#L60](../TensorFrontier/ProjectionGap.lean#L60) |
| [`Cubic.Parity.Projection.parseval`](#theorem-cubic.parity.projection.parseval) | theorem | Mathlib only | [WalshTable.lean#L27](../TensorFrontier/WalshTable.lean#L27) |
| [`Cubic.Parity.Projection.precompute`](#theorem-cubic.parity.projection.precompute) | theorem | Mathlib only | [PlainCover.lean#L50](../TensorFrontier/PlainCover.lean#L50) |
| [`Cubic.Parity.Projection.pure_labels`](#theorem-cubic.parity.projection.pure_labels) | theorem | Mathlib only | [ChooseLabels.lean#L41](../TensorFrontier/ChooseLabels.lean#L41) |
| [`Cubic.Parity.Projection.query_bound`](#theorem-cubic.parity.projection.query_bound) | theorem | Mathlib only | [QuerySound.lean#L29](../TensorFrontier/QuerySound.lean#L29) |
| [`Cubic.Parity.Projection.query_complete`](#theorem-cubic.parity.projection.query_complete) | theorem | Mathlib only | [TruthTable.lean#L28](../TensorFrontier/TruthTable.lean#L28) |
| [`Cubic.Parity.Projection.reduce`](#theorem-cubic.parity.projection.reduce) | theorem | Core | [ProjectionGap.lean#L45](../TensorFrontier/ProjectionGap.lean#L45) |
| [`Cubic.Parity.Wheel.rounding`](#theorem-cubic.parity.wheel.rounding) | theorem | Mathlib only | [WheelCut.lean#L76](../TensorFrontier/WheelCut.lean#L76) |
| [`Cubic.Parity.cubic`](#theorem-cubic.parity.cubic) | theorem | Core | [DeterministicParity.lean#L51](../TensorFrontier/DeterministicParity.lean#L51) |
| [`Cubic.Parity.deterministic`](#theorem-cubic.parity.deterministic) | theorem | Core | [DeterministicParity.lean#L57](../TensorFrontier/DeterministicParity.lean#L57) |
| [`Cubic.Parity.direct`](#theorem-cubic.parity.direct) | theorem | Core | [DeterministicParity.lean#L31](../TensorFrontier/DeterministicParity.lean#L31) |
| [`Cubic.Parity.large_hard`](#theorem-cubic.parity.large_hard) | theorem | Core | [LargeParity.lean#L19](../TensorFrontier/LargeParity.lean#L19) |
| [`Cubic.Parity.long_compare`](#theorem-cubic.parity.long_compare) | theorem | Core | [ParityThreshold.lean#L72](../TensorFrontier/ParityThreshold.lean#L72) |
| [`Cubic.Parity.short_compare`](#theorem-cubic.parity.short_compare) | theorem | Core | [ParityThreshold.lean#L58](../TensorFrontier/ParityThreshold.lean#L58) |
| [`Cubic.Parity.sized_hard`](#theorem-cubic.parity.sized_hard) | theorem | Core | [ParityThreshold.lean#L47](../TensorFrontier/ParityThreshold.lean#L47) |
| [`Cubic.Parity.strengthen`](#theorem-cubic.parity.strengthen) | theorem | Core | [JointTolerance.lean#L45](../TensorFrontier/JointTolerance.lean#L45) |
| [`Cubic.Parity.test_maximum`](#theorem-cubic.parity.test_maximum) | theorem | Mathlib only | [ParityGate.lean#L63](../TensorFrontier/ParityGate.lean#L63) |
| [`Cubic.Parity.twelve`](#theorem-cubic.parity.twelve) | theorem | Mathlib only | [WheelCut.lean#L35](../TensorFrontier/WheelCut.lean#L35) |
| [`Cubic.Subcubic.cut_formula`](#theorem-cubic.subcubic.cut_formula) | theorem | Mathlib only | [DoubleCut.lean#L29](../TensorFrontier/DoubleCut.lean#L29) |
| [`Cubic.Subcubic.regularization`](#theorem-cubic.subcubic.regularization) | theorem | Mathlib only | [DoubleCut.lean#L65](../TensorFrontier/DoubleCut.lean#L65) |
| [`Cubic.Subcubic.total_lower`](#theorem-cubic.subcubic.total_lower) | theorem | Mathlib only | [Subcubic.lean#L53](../TensorFrontier/Subcubic.lean#L53) |
| [`Cubic.Subcubic.total_upper`](#theorem-cubic.subcubic.total_upper) | theorem | Mathlib only | [Subcubic.lean#L60](../TensorFrontier/Subcubic.lean#L60) |
| [`Cubic.TwoSides.bound`](#theorem-cubic.twosides.bound) | theorem | Core | [DiagonalMinor.lean#L72](../TensorFrontier/DiagonalMinor.lean#L72) |
| [`Cubic.Valid.four`](#theorem-cubic.valid.four) | theorem | Mathlib only | [FourMass.lean#L44](../TensorFrontier/FourMass.lean#L44) |
| [`Cubic.Valid.half_budget`](#theorem-cubic.valid.half_budget) | theorem | Mathlib only | [TerminalCost.lean#L94](../TensorFrontier/TerminalCost.lean#L94) |
| [`Cubic.Valid.rounding`](#theorem-cubic.valid.rounding) | theorem | Mathlib only | [DiameterRound.lean#L55](../TensorFrontier/DiameterRound.lean#L55) |
| [`Cubic.crossing_rank`](#theorem-cubic.crossing_rank) | theorem | Core | [CrossingRank.lean#L45](../TensorFrontier/CrossingRank.lean#L45) |
| [`Cubic.gap_constants`](#theorem-cubic.gap_constants) | theorem | Core | [CubicGap.lean#L46](../TensorFrontier/CubicGap.lean#L46) |
| [`Cubic.local_reduction`](#theorem-cubic.local_reduction) | theorem | Core | [CubicGap.lean#L35](../TensorFrontier/CubicGap.lean#L35) |

<a id="theorem-cubic.girth.branch.budget"></a>

### [`Cubic.Girth.Branch.budget`](../TensorFrontier/RouteBudget.lean#L79)

```lean
∀ {V : Type} [inst : Fintype V] {d : V → V → ℝ} {P Q a b c : V}
  {t r z : TensorFrontier.Cubic.Tri V} {f : Fin 3 → Fin 5 → ℝ},
  TensorFrontier.Cubic.Girth.Branch d t r z a b c f →
    TensorFrontier.Cubic.Valid d →
      TensorFrontier.Cubic.Diameter d P Q →
        TensorFrontier.Cubic.error d P Q t / 2 ≤ ∑ i, ∑ k, f i k
```

52 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.large.egirth"></a>

### [`Cubic.Girth.Large.egirth`](../TensorFrontier/NetworkGirth.lean#L18)

```lean
∀ {g : ℕ} {V : Type} {G : TensorFrontier.Cubic.Network V},
  TensorFrontier.Cubic.Girth.Large G g → ↑g ≤ (TensorFrontier.Cubic.Girth.underlying G).egirth
```

15 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.plug.rising.spread"></a>

### [`Cubic.Girth.Plug.Rising.spread`](../TensorFrontier/HeightBound.lean#L21)

```lean
∀ {g : ℕ} {X : Type} {D : TensorFrontier.Cubic.Girth.Plug X},
  D.Rising g →
    ∀ (S : Finset (TensorFrontier.Cubic.Girth.Site X)),
      ∀ v ∈ S,
        (∃ i, D.step v i ∈ S) →
          (∀ z ∈ S, z ≠ v → ∃ i j, i ≠ j ∧ D.step z i ∈ S ∧ D.step z j ∈ S) → g ≤ S.card
```

10 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.plug.route"></a>

### [`Cubic.Girth.Plug.route`](../TensorFrontier/PlugCost.lean#L94)

```lean
∀ {X V : Type} {d : V → V → ℝ} (D : TensorFrontier.Cubic.Girth.Plug X) (T F : X → V)
  [inst : Fintype X] [inst_1 : Fintype V],
  TensorFrontier.Cubic.Valid d →
    ∀ (u v : V), TensorFrontier.Cubic.Girth.Route d u v (D.loss T F d u v)
```

30 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.plug.via_matching"></a>

### [`Cubic.Girth.Plug.via_matching`](../TensorFrontier/PlugCost.lean#L67)

```lean
∀ {X V : Type} {d : V → V → ℝ} (D : TensorFrontier.Cubic.Girth.Plug X) (T F : X → V)
  [inst : Fintype X] [inst_1 : Fintype V],
  TensorFrontier.Cubic.Valid d →
    ∀ (u : V),
      d u (T D.origin) ≤
        2 * ∑ x, TensorFrontier.Cubic.Valid.defect d (D.source T u x) (F x) +
          2 * ∑ x, TensorFrontier.Cubic.Valid.defect d (T x) (F ((D.link 1) x))
```

19 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.words.rising"></a>

### [`Cubic.Girth.Words.rising`](../TensorFrontier/RisingGraph.lean#L82)

```lean
∀ {g : ℕ}, 0 < g → (TensorFrontier.Cubic.Girth.Words.graph g).Rising g
```

31 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.words.simple"></a>

### [`Cubic.Girth.Words.simple`](../TensorFrontier/RisingGraph.lean#L77)

```lean
∀ {g : ℕ}, 0 < g → (TensorFrontier.Cubic.Girth.Words.graph g).Simple
```

31 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.cat_eq"></a>

### [`Cubic.Girth.cat_eq`](../TensorFrontier/PlugCut.lean#L77)

```lean
∀ {X V : Type} (G : TensorFrontier.Cubic.Network V) (D : TensorFrontier.Cubic.Girth.Plug X)
  [inst : Fintype X] [inst_1 : Fintype V] [Nonempty V],
  (TensorFrontier.Cubic.Girth.replace G D).kappa = TensorFrontier.Cubic.Girth.result G X
```

219 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.construction"></a>

### [`Cubic.Girth.construction`](../TensorFrontier/PlugGap.lean#L92)

```lean
∀ {g : ℕ} {V : Type} [inst : Fintype V] (G : TensorFrontier.Cubic.Network V),
  0 < g →
    have H := TensorFrontier.Cubic.Girth.replace G (TensorFrontier.Cubic.Girth.Words.graph g);
    H.Simple ∧
      (∀ (z : TensorFrontier.Cubic.Girth.Vertex V (TensorFrontier.Cubic.Girth.Words.State g)),
          Fintype.card { w // H.Adj z w } = 3) ∧
        ↑g ≤ (TensorFrontier.Cubic.Girth.underlying H).egirth ∧
          Fintype.card
                (TensorFrontier.Cubic.Girth.Vertex V (TensorFrontier.Cubic.Girth.Words.State g)) =
              Fintype.card V *
                (21 + 60 * Fintype.card (TensorFrontier.Cubic.Girth.Words.State g)) ∧
            ∀
              (p :
                TensorFrontier.Cubic.Port
                  (TensorFrontier.Cubic.Girth.Vertex V
                    (TensorFrontier.Cubic.Girth.Words.State g))),
              H.mate p =
                TensorFrontier.Cubic.Girth.reply G
                  (TensorFrontier.Cubic.Girth.request (TensorFrontier.Cubic.Girth.Words.graph g)
                    p)
```

149 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.cut_eq"></a>

### [`Cubic.Girth.cut_eq`](../TensorFrontier/PlugCut.lean#L74)

```lean
∀ {X V : Type} (G : TensorFrontier.Cubic.Network V) (D : TensorFrontier.Cubic.Girth.Plug X)
  [inst : Fintype X] [inst_1 : Fintype V] [Nonempty V],
  (TensorFrontier.Cubic.Girth.replace G D).maxCut = TensorFrontier.Cubic.Girth.result G X
```

216 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.dimension"></a>

### [`Cubic.Girth.dimension`](../TensorFrontier/PlugRanks.lean#L80)

```lean
∀ {X V : Type} {n : ℕ} [Fintype V] [Fintype X] (G : TensorFrontier.Cubic.Network V)
  (D : TensorFrontier.Cubic.Girth.Plug X) (e : Fin n ≃ TensorFrontier.Cubic.Girth.Vertex V X),
  D.Simple →
    ∀ (i : Fin n),
      Fintype.card (TensorFrontier.Leg ((TensorFrontier.Cubic.Girth.replace G D).edge e) 2 i) = 8
```

81 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.estimate"></a>

### [`Cubic.Girth.estimate`](../TensorFrontier/PlugGap.lean#L39)

```lean
∀ {V : Type} {a b : ℝ} [inst : Fintype V] (G : TensorFrontier.Cubic.Network V) (X : Type)
  [inst_1 : Fintype X],
  b = TensorFrontier.Cubic.Girth.result G X →
    |a - b| ≤ TensorFrontier.Cubic.Girth.tolerance X * b →
      |a - TensorFrontier.Cubic.Girth.overhead X * ↑(Fintype.card V) - G.maxCut| ≤
        1 / 1000 * G.maxCut
```

38 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.exact_value"></a>

### [`Cubic.Girth.exact_value`](../TensorFrontier/PlugGap.lean#L76)

```lean
∀ {X V : Type} {b : ℝ} {n : ℕ} [inst : Fintype V] (G : TensorFrontier.Cubic.Network V)
  [Nonempty V] [inst_2 : Fintype X] (D : TensorFrontier.Cubic.Girth.Plug X),
  D.Simple →
    ∀ (F : Type u_1) [inst_3 : Field F] (e : Fin n ≃ TensorFrontier.Cubic.Girth.Vertex V X),
      TensorFrontier.Cubic.Girth.Objective (TensorFrontier.Cubic.Girth.replace G D) F e b →
        b = TensorFrontier.Cubic.Girth.result G X
```

421 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.girth.exponents"></a>

### [`Cubic.Girth.exponents`](../TensorFrontier/PlugRanks.lean#L70)

```lean
∀ {X V : Type} {n : ℕ} [inst : Fintype V] [Nonempty V] [inst_2 : Fintype X]
  (G : TensorFrontier.Cubic.Network V) (D : TensorFrontier.Cubic.Girth.Plug X) (F : Type u_1)
  [inst_3 : Field F] (e : Fin n ≃ TensorFrontier.Cubic.Girth.Vertex V X),
  D.Simple →
    have T := (TensorFrontier.Cubic.Girth.replace G D).tensor F e;
    (TensorFrontier.Cubic.Girth.replace G D).exponent F e =
        TensorFrontier.Cubic.Girth.result G X ∧
      TensorFrontier.Cubic.Relax.rate (TensorFrontier.Cubic.Relax.supportRank T) =
          TensorFrontier.Cubic.Girth.result G X ∧
        TensorFrontier.Cubic.Relax.rate (TensorFrontier.Cubic.Relax.borderRank T) =
            TensorFrontier.Cubic.Girth.result G X ∧
          TensorFrontier.Cubic.Relax.rate (TensorFrontier.Cubic.Relax.borderSupportRank T) =
            TensorFrontier.Cubic.Girth.result G X
```

412 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.girth.gap"></a>

### [`Cubic.Girth.gap`](../TensorFrontier/PlugGap.lean#L103)

```lean
∀ {g : ℕ} {V : Type} {a b low : ℝ} {n : ℕ} [inst : Fintype V] (G : TensorFrontier.Cubic.Network V)
  [Nonempty V],
  0 < g →
    ∀ (F : Type u_1) [inst_2 : Field F]
      (e :
        Fin n ≃ TensorFrontier.Cubic.Girth.Vertex V (TensorFrontier.Cubic.Girth.Words.State g)),
      TensorFrontier.Cubic.Girth.Objective
          (TensorFrontier.Cubic.Girth.replace G (TensorFrontier.Cubic.Girth.Words.graph g)) F e
          b →
        |a - b| ≤
            TensorFrontier.Cubic.Girth.tolerance (TensorFrontier.Cubic.Girth.Words.State g) * b →
          0 < low →
            0 < TensorFrontier.Cubic.Girth.tolerance (TensorFrontier.Cubic.Girth.Words.State g) ∧
              b =
                  TensorFrontier.Cubic.Girth.overhead (TensorFrontier.Cubic.Girth.Words.State g) *
                      ↑(Fintype.card V) +
                    G.maxCut ∧
                (G.maxCut ≤ low →
                    ¬TensorFrontier.Cubic.Girth.test (TensorFrontier.Cubic.Girth.Words.State g)
                        (Fintype.card V) a low) ∧
                  (TensorFrontier.Cubic.ratio * low ≤ G.maxCut →
                    TensorFrontier.Cubic.Girth.test (TensorFrontier.Cubic.Girth.Words.State g)
                      (Fintype.card V) a low)
```

471 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.girth.high"></a>

### [`Cubic.Girth.high`](../TensorFrontier/PlugGirth.lean#L115)

```lean
∀ {g : ℕ} {X V : Type} {D : TensorFrontier.Cubic.Girth.Plug X} [Fintype X]
  (G : TensorFrontier.Cubic.Network V),
  D.Rising g →
    ↑g ≤ (TensorFrontier.Cubic.Girth.underlying (TensorFrontier.Cubic.Girth.replace G D)).egirth
```

90 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.lifted"></a>

### [`Cubic.Girth.lifted`](../TensorFrontier/PlugCut.lean#L60)

```lean
∀ {X V : Type} (G : TensorFrontier.Cubic.Network V) (D : TensorFrontier.Cubic.Girth.Plug X)
  [inst : Fintype X] [inst_1 : Fintype V] (c : V → Bool),
  (TensorFrontier.Cubic.Girth.replace G D).value (TensorFrontier.Cubic.Girth.extendCut c) =
    TensorFrontier.Cubic.Girth.overhead X * ↑(Fintype.card V) + G.value c
```

144 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.one_query"></a>

### [`Cubic.Girth.one_query`](../TensorFrontier/PlugSimple.lean#L70)

```lean
∀ {X V : Type} (G : TensorFrontier.Cubic.Network V) (D : TensorFrontier.Cubic.Girth.Plug X)
  (p : TensorFrontier.Cubic.Port (TensorFrontier.Cubic.Girth.Vertex V X)),
  (TensorFrontier.Cubic.Girth.replace G D).mate p =
    TensorFrontier.Cubic.Girth.reply G (TensorFrontier.Cubic.Girth.request D p)
```

76 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.positive"></a>

### [`Cubic.Girth.positive`](../TensorFrontier/PlugGap.lean#L32)

```lean
∀ (X : Type) [inst : Fintype X], 0 < TensorFrontier.Cubic.Girth.tolerance X
```

8 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.ptolemy_eq"></a>

### [`Cubic.Girth.ptolemy_eq`](../TensorFrontier/PlugCut.lean#L80)

```lean
∀ {X V : Type} (G : TensorFrontier.Cubic.Network V) (D : TensorFrontier.Cubic.Girth.Plug X)
  [inst : Fintype X] [inst_1 : Fintype V] [Nonempty V],
  (TensorFrontier.Cubic.Girth.replace G D).kappaP = TensorFrontier.Cubic.Girth.result G X
```

219 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.upper"></a>

### [`Cubic.Girth.upper`](../TensorFrontier/PlugUpper.lean#L69)

```lean
∀ {X V : Type} (G : TensorFrontier.Cubic.Network V) (D : TensorFrontier.Cubic.Girth.Plug X)
  [inst : Fintype V] [inst_1 : Fintype X] [Nonempty V]
  (d : TensorFrontier.Cubic.Girth.Vertex V X → TensorFrontier.Cubic.Girth.Vertex V X → ℝ),
  TensorFrontier.Cubic.Valid d →
    (TensorFrontier.Cubic.Girth.replace G D).score d ≤ TensorFrontier.Cubic.Girth.result G X
```

179 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.girth.within"></a>

### [`Cubic.Girth.within`](../TensorFrontier/PlugRanks.lean#L59)

```lean
∀ {X V : Type} {n : ℕ} [inst : Fintype V] [Nonempty V] [inst_2 : Fintype X]
  (G : TensorFrontier.Cubic.Network V) (D : TensorFrontier.Cubic.Girth.Plug X) (F : Type u_1)
  [inst_3 : Field F] (e : Fin n ≃ TensorFrontier.Cubic.Girth.Vertex V X),
  D.Simple →
    ∀ {R : ℕ → ℕ → Prop},
      TensorFrontier.Cubic.Relax.Within ((TensorFrontier.Cubic.Girth.replace G D).tensor F e) R →
        TensorFrontier.Cubic.Relax.rate R = TensorFrontier.Cubic.Girth.result G X ∧
          Filter.Tendsto (fun s => Real.logb 2 ↑(TensorFrontier.Cubic.Relax.cost R s) / ↑s)
            Filter.atTop (nhds (TensorFrontier.Cubic.Girth.result G X))
```

402 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.additive.amplify"></a>

### [`Cubic.Hardness.Additive.amplify`](../TensorFrontier/CutCopies.lean#L85)

```lean
∀ {n r : ℕ} {c a ε s t : ℝ} {u v : ℚ} {b : Bool} (G : TensorFrontier.Cubic.Subcubic (Fin n)),
  0 < n →
    s < ↑u →
      u < v →
        ↑v < t →
          0 ≤ c →
            TensorFrontier.Cubic.Hardness.Paired.Gap s t G b →
              0 < r →
                ε ≤ ↑r * ((↑v - ↑u) / 6) →
                  |a - ↑r * TensorFrontier.Cubic.Hardness.Paired.amount G c| ≤ ε * ↑n →
                    (TensorFrontier.Cubic.Hardness.Paired.threshold u v c n G.total (a / ↑r) ↔
                      b = true)
```

73 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.additive.any_additive_error"></a>

### [`Cubic.Hardness.Additive.any_additive_error`](../TensorFrontier/AbsoluteError.lean#L21)

```lean
(∃ ε γ,
    0 < ε ∧
      ε < 1 / 2 ∧
        1 / 2 < γ ∧
          TensorFrontier.Cubic.Hardness.NPHard
            (TensorFrontier.Cubic.Hardness.Paired.Input ((1 - ε) * γ) γ)) →
  ∃ u v,
    u < v ∧
      ∀ (η : ℝ),
        0 ≤ η →
          ∃ r,
            0 < r ∧
              ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
                TensorFrontier.Cubic.Hardness.DisjointAnswers
                    (TensorFrontier.Cubic.Hardness.Additive.tri F m r u v η) ∧
                  TensorFrontier.Cubic.Hardness.NPHard
                      (TensorFrontier.Cubic.Hardness.Additive.tri F m r u v η) ∧
                    ∀ g > 0,
                      TensorFrontier.Cubic.Hardness.DisjointAnswers
                          (TensorFrontier.Cubic.Hardness.Additive.sparseGraph F m r u v η g) ∧
                        TensorFrontier.Cubic.Hardness.NPHard
                          (TensorFrontier.Cubic.Hardness.Additive.sparseGraph F m r u v η g)
```

734 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.additive.copies_amount"></a>

### [`Cubic.Hardness.Additive.copies_amount`](../TensorFrontier/CutCopies.lean#L54)

```lean
∀ {n r : ℕ} {c : ℝ} (G : TensorFrontier.Cubic.Subcubic (Fin n)),
  c * ↑(Fintype.card (Fin r × Fin n × Bool)) + (G.double.copies r).maxCut =
    ↑r * TensorFrontier.Cubic.Hardness.Paired.amount G c
```

33 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.additive.girth_reduction"></a>

### [`Cubic.Hardness.Additive.girth_reduction`](../TensorFrontier/AdditiveGap.lean#L86)

```lean
∀ {r g : ℕ} {s t ε : ℝ} {u v : ℚ} (F : Type u_1) [inst : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure),
  0 < r →
    0 ≤ ε →
      ε ≤ ↑r * ((↑v - ↑u) / 6) →
        s < ↑u →
          u < v →
            ↑v < t →
              TensorFrontier.Cubic.Hardness.NPHard
                  (TensorFrontier.Cubic.Hardness.Paired.Input s t) →
                0 < g →
                  TensorFrontier.Cubic.Hardness.NPHard
                    (TensorFrontier.Cubic.Hardness.Additive.sparseGraph F m r u v ε g)
```

639 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.additive.rational_comparison"></a>

### [`Cubic.Hardness.Additive.rational_comparison`](../TensorFrontier/AbsoluteError.lean#L17)

```lean
∀ (u v : ℚ) (c r n d : ℕ) (a : ℚ),
  TensorFrontier.Cubic.Hardness.Paired.threshold u v (↑c) n d (↑a / ↑r) ↔
    (u + v) * ↑d < 2 * (a / ↑r - (2 * ↑c + 3) * ↑n + ↑d)
```

5 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.additive.room"></a>

### [`Cubic.Hardness.Additive.room`](../TensorFrontier/CutCopies.lean#L62)

```lean
∀ {n : ℕ} {c : ℝ} {u v : ℚ} (G : TensorFrontier.Cubic.Subcubic (Fin n)),
  u < v →
    0 ≤ c →
      (↑v - ↑u) / 6 * ↑n ≤
        TensorFrontier.Cubic.Hardness.Paired.error u v c *
          TensorFrontier.Cubic.Hardness.Paired.amount G c
```

43 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.additive.scale_exists"></a>

### [`Cubic.Hardness.Additive.scale_exists`](../TensorFrontier/CutCopies.lean#L77)

```lean
∀ {u v : ℚ} (ε : ℝ), u < v → ∃ r, 0 < r ∧ ε ≤ ↑r * ((↑v - ↑u) / 6)
```

1 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.additive.table_inj"></a>

### [`Cubic.Hardness.Additive.table_inj`](../TensorFrontier/CopyWords.lean#L19)

```lean
∀ {n r : ℕ} {B : Type} (G H : TensorFrontier.Cubic.Hardness.Additive.Graph n r B),
  TensorFrontier.Cubic.Hardness.Additive.table G =
      TensorFrontier.Cubic.Hardness.Additive.table H →
    G = H
```

20 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.additive.transfer"></a>

### [`Cubic.Hardness.Additive.transfer`](../TensorFrontier/AdditiveGap.lean#L48)

```lean
∀ {B : Type} {r : ℕ} {s t ε c : ℝ} {u v : ℚ} (F : Type u_1) [inst : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure) [inst_1 : Fintype B]
  (ad : TensorFrontier.Cubic.Hardness.Additive.Condition r B)
  (R : TensorFrontier.Cubic.Hardness.Scheme B),
  0 ≤ c →
    0 < r →
      0 ≤ ε →
        ε ≤ ↑r * ((↑v - ↑u) / 6) →
          s < ↑u →
            u < v →
              ↑v < t →
                (∀ (n : ℕ) (G : TensorFrontier.Cubic.Subcubic (Fin n)),
                    0 < n →
                      ∃ K,
                        TensorFrontier.Cubic.Hardness.Paired.connects R (G.double.copies r) K ∧
                          TensorFrontier.Cubic.Network.Simple K ∧
                            ad n K ∧
                              m.price K F
                                  (TensorFrontier.Cubic.Hardness.enumeration
                                    ((Fin r × Fin n × Bool) × B)) =
                                ↑r * TensorFrontier.Cubic.Hardness.Paired.amount G c) →
                  TensorFrontier.Cubic.Hardness.NPHard
                      (TensorFrontier.Cubic.Hardness.Paired.Input s t) →
                    TensorFrontier.Cubic.Hardness.NPHard
                      (TensorFrontier.Cubic.Hardness.Additive.Promise F m ad u v c ε)
```

196 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.additive.transform"></a>

### [`Cubic.Hardness.Additive.transform`](../TensorFrontier/CopyWords.lean#L32)

```lean
∀ {n r : ℕ} {B : Type} (G : TensorFrontier.Cubic.Subcubic (Fin n))
  (R : TensorFrontier.Cubic.Hardness.Scheme B)
  (K : TensorFrontier.Cubic.Hardness.Additive.Graph n r B),
  TensorFrontier.Cubic.Hardness.Paired.connects R (G.double.copies r) K →
    List.map
        (TensorFrontier.Cubic.Hardness.convert
          (TensorFrontier.Cubic.Hardness.Additive.repeatLetter r R))
        (TensorFrontier.Cubic.Hardness.Paired.word G) =
      TensorFrontier.Cubic.Hardness.encode (TensorFrontier.Cubic.Hardness.Paired.sizeTag G.total)
        (TensorFrontier.Cubic.Hardness.Additive.table K)
```

63 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.additive.triangle_reduction"></a>

### [`Cubic.Hardness.Additive.triangle_reduction`](../TensorFrontier/AdditiveGap.lean#L65)

```lean
∀ {r : ℕ} {s t ε : ℝ} {u v : ℚ} (F : Type u_1) [inst : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure),
  0 < r →
    0 ≤ ε →
      ε ≤ ↑r * ((↑v - ↑u) / 6) →
        s < ↑u →
          u < v →
            ↑v < t →
              TensorFrontier.Cubic.Hardness.NPHard
                  (TensorFrontier.Cubic.Hardness.Paired.Input s t) →
                TensorFrontier.Cubic.Hardness.NPHard
                  (TensorFrontier.Cubic.Hardness.Additive.tri F m r u v ε)
```

492 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.additive.unique_answer"></a>

### [`Cubic.Hardness.Additive.unique_answer`](../TensorFrontier/AdditiveGap.lean#L29)

```lean
∀ {B : Type} {r : ℕ} {ε c : ℝ} {u v : ℚ} (F : Type u_1) [inst : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure) [inst_1 : Fintype B]
  (ad : TensorFrontier.Cubic.Hardness.Additive.Condition r B),
  0 ≤ ε →
    TensorFrontier.Cubic.Hardness.DisjointAnswers
      (TensorFrontier.Cubic.Hardness.Additive.Promise F m ad u v c ε)
```

104 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.machine.eval_pipe"></a>

### [`Cubic.Hardness.Machine.eval_pipe`](../TensorFrontier/RunWords.lean#L49)

```lean
∀ {A B C : Type} (M : TensorFrontier.Cubic.Hardness.Machine A B)
  (N : TensorFrontier.Cubic.Hardness.Machine B C) [inst : Fintype A] [inst_1 : Fintype B]
  [inst_2 : Fintype C] {t k : ℕ} {x : List A} {y : List B} {z : List C},
  M.eval t x = some y →
    N.eval k y = some z → (M.pipe N).eval ((2 * (x.length + M.cap * t) + 4) * t + k) x = some z
```

95 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.machine.eval_rename"></a>

### [`Cubic.Hardness.Machine.eval_rename`](../TensorFrontier/WordMachine.lean#L71)

```lean
∀ {A B C : Type} (M : TensorFrontier.Cubic.Hardness.Machine A B) (f : B → C) (t : ℕ) (x : List A),
  (M.rename f).eval t x = Option.map (List.map f) (M.eval t x)
```

18 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.machine.run_rename"></a>

### [`Cubic.Hardness.Machine.run_rename`](../TensorFrontier/WordMachine.lean#L60)

```lean
∀ {A B C : Type} (M : TensorFrontier.Cubic.Hardness.Machine A B) (f : B → C) (t : ℕ) (q : M.State)
  (l r : List M.Cell), (M.rename f).run t q l r = Option.map (List.map f) (M.run t q l r)
```

16 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.nphard.map"></a>

### [`Cubic.Hardness.NPHard.map`](../TensorFrontier/WordMachine.lean#L108)

```lean
∀ {A B : Type} [inst : Finite A] [inst_1 : Finite B] {p : TensorFrontier.Cubic.Hardness.Problem A}
  {q : TensorFrontier.Cubic.Hardness.Problem B},
  TensorFrontier.Cubic.Hardness.NPHard p →
    ∀ (s : A → B),
      (∀ (w : List A) (b : Bool), p w b → q (List.map s w) b) →
        TensorFrontier.Cubic.Hardness.NPHard q
```

28 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.nphard.post"></a>

### [`Cubic.Hardness.NPHard.post`](../TensorFrontier/WordReduction.lean#L20)

```lean
∀ {A B : Type} [inst : Finite A] [inst_1 : Finite B] {P : TensorFrontier.Cubic.Hardness.Problem A}
  {Q : TensorFrontier.Cubic.Hardness.Problem B},
  TensorFrontier.Cubic.Hardness.NPHard P →
    ∀ (N : TensorFrontier.Cubic.Hardness.Machine A B) (k d : ℕ),
      (∀ (x : List A) (b : Bool),
          P x b →
            ∃ y,
              Q y b ∧
                ∃ t ≤ TensorFrontier.Cubic.Hardness.timeBound k d x.length, N.eval t x = some y) →
        TensorFrontier.Cubic.Hardness.NPHard Q
```

115 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.bounded"></a>

### [`Cubic.Hardness.Paired.bounded`](../TensorFrontier/SubcubicGap.lean#L57)

```lean
∀ {n : ℕ} {c : ℝ} (G : TensorFrontier.Cubic.Subcubic (Fin n)),
  0 ≤ c →
    0 ≤ TensorFrontier.Cubic.Hardness.Paired.amount G c ∧
      TensorFrontier.Cubic.Hardness.Paired.amount G c ≤ (2 * c + 3) * ↑G.total
```

61 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.deterministic"></a>

### [`Cubic.Hardness.Paired.deterministic`](../TensorFrontier/SubcubicHardness.lean#L31)

```lean
(∃ ε γ,
    0 < ε ∧
      ε < 1 / 2 ∧
        1 / 2 < γ ∧
          TensorFrontier.Cubic.Hardness.NPHard
            (TensorFrontier.Cubic.Hardness.Paired.Input ((1 - ε) * γ) γ)) →
  ∃ u v,
    u < v ∧
      0 < TensorFrontier.Cubic.Hardness.Paired.error u v 30 ∧
        ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
          TensorFrontier.Cubic.Hardness.DisjointAnswers
              (TensorFrontier.Cubic.Hardness.Paired.triangle F m u v) ∧
            TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Hardness.Paired.triangle F m u v) ∧
              ∀ g > 0,
                0 <
                    TensorFrontier.Cubic.Hardness.Paired.error u v
                      (TensorFrontier.Cubic.Girth.overhead
                        (TensorFrontier.Cubic.Girth.Words.State g)) ∧
                  TensorFrontier.Cubic.Hardness.DisjointAnswers
                      (TensorFrontier.Cubic.Hardness.Paired.girth F m u v g) ∧
                    TensorFrontier.Cubic.Hardness.NPHard
                      (TensorFrontier.Cubic.Hardness.Paired.girth F m u v g)
```

719 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.paired.girth_hardness"></a>

### [`Cubic.Hardness.Paired.girth_hardness`](../TensorFrontier/PairedTarget.lean#L77)

```lean
∀ {g : ℕ} {s t : ℝ} {u v : ℚ} (F : Type u_1) [inst : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure),
  s < ↑u →
    u < v →
      ↑v < t →
        TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.Paired.Input s t) →
          0 < g →
            TensorFrontier.Cubic.Hardness.NPHard
              (TensorFrontier.Cubic.Hardness.Paired.girth F m u v g)
```

625 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.paired.integral_overhead"></a>

### [`Cubic.Hardness.Paired.integral_overhead`](../TensorFrontier/SubcubicHardness.lean#L27)

```lean
∀ (X : Type) [inst : Fintype X],
  TensorFrontier.Cubic.Girth.overhead X = ↑(30 * (3 * Fintype.card X + 1))
```

5 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.packed_inj"></a>

### [`Cubic.Hardness.Paired.packed_inj`](../TensorFrontier/DoubleWord.lean#L47)

```lean
∀ {n : ℕ} {B : Type} (G H : TensorFrontier.Cubic.Hardness.Paired.Output n B),
  TensorFrontier.Cubic.Hardness.Paired.packed G = TensorFrontier.Cubic.Hardness.Paired.packed H →
    G = H
```

18 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.rational_error"></a>

### [`Cubic.Hardness.Paired.rational_error`](../TensorFrontier/SubcubicHardness.lean#L23)

```lean
∀ (u v : ℚ) (c : ℕ),
  TensorFrontier.Cubic.Hardness.Paired.error u v ↑c = ↑((v - u) / (4 * (2 * ↑c + 3)))
```

5 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.rational_test"></a>

### [`Cubic.Hardness.Paired.rational_test`](../TensorFrontier/SubcubicHardness.lean#L18)

```lean
∀ (u v : ℚ) (c n d : ℕ) (a : ℚ),
  TensorFrontier.Cubic.Hardness.Paired.threshold u v (↑c) n d ↑a ↔
    (u + v) * ↑d < 2 * (a - (2 * ↑c + 3) * ↑n + ↑d)
```

4 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.reduction"></a>

### [`Cubic.Hardness.Paired.reduction`](../TensorFrontier/PairedTarget.lean#L39)

```lean
∀ {B : Type} {s t c : ℝ} {u v : ℚ} (F : Type u_1) [inst : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure) [inst_1 : Fintype B]
  (ad : TensorFrontier.Cubic.Hardness.Paired.Admissible B)
  (R : TensorFrontier.Cubic.Hardness.Scheme B),
  0 ≤ c →
    s < ↑u →
      u < v →
        ↑v < t →
          (∀ (n : ℕ) (G : TensorFrontier.Cubic.Subcubic (Fin n)),
              0 < n →
                ∃ K,
                  TensorFrontier.Cubic.Hardness.Paired.connects R G.double K ∧
                    TensorFrontier.Cubic.Network.Simple K ∧
                      ad n K ∧
                        m.price K F
                            (TensorFrontier.Cubic.Hardness.enumeration ((Fin n × Bool) × B)) =
                          TensorFrontier.Cubic.Hardness.Paired.amount G c) →
            TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Hardness.Paired.Input s t) →
              TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Hardness.Paired.ProblemAt F m ad u v c)
```

186 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.separate"></a>

### [`Cubic.Hardness.Paired.separate`](../TensorFrontier/SubcubicGap.lean#L66)

```lean
∀ {n : ℕ} {s t c a : ℝ} {u v : ℚ} {b : Bool} (G : TensorFrontier.Cubic.Subcubic (Fin n)),
  0 < n →
    s < ↑u →
      u < v →
        ↑v < t →
          0 ≤ c →
            TensorFrontier.Cubic.Hardness.Paired.Gap s t G b →
              |a - TensorFrontier.Cubic.Hardness.Paired.amount G c| ≤
                  TensorFrontier.Cubic.Hardness.Paired.error u v c *
                    TensorFrontier.Cubic.Hardness.Paired.amount G c →
                (TensorFrontier.Cubic.Hardness.Paired.threshold u v c n G.total a ↔ b = true)
```

70 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.source_inj"></a>

### [`Cubic.Hardness.Paired.source_inj`](../TensorFrontier/DoubleWord.lean#L26)

```lean
∀ {n : ℕ} (G H : TensorFrontier.Cubic.Subcubic (Fin n)),
  TensorFrontier.Cubic.Hardness.Paired.source G = TensorFrontier.Cubic.Hardness.Paired.source H →
    G = H
```

12 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.source_unique"></a>

### [`Cubic.Hardness.Paired.source_unique`](../TensorFrontier/SubcubicGap.lean#L26)

```lean
∀ {s t : ℝ},
  s < t →
    TensorFrontier.Cubic.Hardness.DisjointAnswers (TensorFrontier.Cubic.Hardness.Paired.Input s t)
```

51 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.translate"></a>

### [`Cubic.Hardness.Paired.translate`](../TensorFrontier/DoubleWord.lean#L82)

```lean
∀ {n : ℕ} {B : Type} (R : TensorFrontier.Cubic.Hardness.Scheme B)
  (G : TensorFrontier.Cubic.Subcubic (Fin n))
  (K : TensorFrontier.Cubic.Hardness.Paired.Output n B),
  TensorFrontier.Cubic.Hardness.Paired.connects R G.double K →
    List.map
        (TensorFrontier.Cubic.Hardness.convert (TensorFrontier.Cubic.Hardness.Paired.letter R))
        (TensorFrontier.Cubic.Hardness.Paired.word G) =
      TensorFrontier.Cubic.Hardness.encode (TensorFrontier.Cubic.Hardness.Paired.sizeTag G.total)
        (TensorFrontier.Cubic.Hardness.Paired.packed K)
```

54 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.paired.triangle_hardness"></a>

### [`Cubic.Hardness.Paired.triangle_hardness`](../TensorFrontier/PairedTarget.lean#L59)

```lean
∀ {s t : ℝ} {u v : ℚ} (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
  s < ↑u →
    u < v →
      ↑v < t →
        TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.Paired.Input s t) →
          TensorFrontier.Cubic.Hardness.NPHard
            (TensorFrontier.Cubic.Hardness.Paired.triangle F m u v)
```

478 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.paired.unique"></a>

### [`Cubic.Hardness.Paired.unique`](../TensorFrontier/PairedTarget.lean#L26)

```lean
∀ {B : Type} {c : ℝ} {u v : ℚ} (F : Type u_1) [inst : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure) [inst_1 : Fintype B]
  (ad : TensorFrontier.Cubic.Hardness.Paired.Admissible B),
  u < v →
    0 ≤ c →
      TensorFrontier.Cubic.Hardness.DisjointAnswers
        (TensorFrontier.Cubic.Hardness.Paired.ProblemAt F m ad u v c)
```

105 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.poly.rename"></a>

### [`Cubic.Hardness.Poly.rename`](../TensorFrontier/WordMachine.lean#L82)

```lean
∀ {A B C : Type} [inst : Finite A] [inst_1 : Finite B] [inst_2 : Finite C] {f : List A → List B},
  TensorFrontier.Cubic.Hardness.Poly f →
    ∀ (s : B → C), TensorFrontier.Cubic.Hardness.Poly fun x => List.map s (f x)
```

21 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.randomhard.map"></a>

### [`Cubic.Hardness.RandomHard.map`](../TensorFrontier/RandomReduction.lean#L32)

```lean
∀ {A B : Type} [inst : Finite A] [inst_1 : Finite B] {p : TensorFrontier.Cubic.Hardness.Problem A}
  {q : TensorFrontier.Cubic.Hardness.Problem B},
  TensorFrontier.Cubic.Hardness.RandomHard p →
    ∀ (s : A → B),
      (∀ (w : List A) (b : Bool), p w b → q (List.map s w) b) →
        TensorFrontier.Cubic.Hardness.RandomHard q
```

30 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.rows.rule.quadratic"></a>

### [`Cubic.Hardness.Rows.Rule.quadratic`](../TensorFrontier/EdgeQuadratic.lean#L52)

```lean
∀ {I H M R B : Type} (P : TensorFrontier.Cubic.Hardness.Rows.Rule M R B) (head : H → B)
  (label : I → M) [inst : Fintype H] [inst_1 : Fintype M] [inst_2 : Fintype R] (header : List H)
  (cols : List (TensorFrontier.Cubic.Hardness.Rows.Col I)) (l : List I),
  ∃
    t ≤
      TensorFrontier.Cubic.Hardness.timeBound 5 2
        (TensorFrontier.Cubic.Hardness.Rows.Rule.word label header cols l).length,
    (P.sweeper head).machine.eval t
        (TensorFrontier.Cubic.Hardness.Rows.Rule.word label header cols l) =
      some (List.map head header ++ P.answer label cols [] l)
```

161 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.scheme.translate"></a>

### [`Cubic.Hardness.Scheme.translate`](../TensorFrontier/PortEncoding.lean#L79)

```lean
∀ {B : Type} {n : ℕ} (R : TensorFrontier.Cubic.Hardness.Scheme B)
  (G : TensorFrontier.Cubic.Network (Fin n)) (K : TensorFrontier.Cubic.Network (Fin n × B)),
  R.Connects G K →
    ∀ (p : TensorFrontier.Cubic.Hardness.Parameter),
      List.map (TensorFrontier.Cubic.Hardness.convert R.letter)
          (TensorFrontier.Cubic.Hardness.encode p (TensorFrontier.Cubic.Hardness.matrix G)) =
        TensorFrontier.Cubic.Hardness.encode p (TensorFrontier.Cubic.Hardness.block K)
```

33 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.sweeper.eval"></a>

### [`Cubic.Hardness.Sweeper.eval`](../TensorFrontier/EdgeExecution.lean#L82)

```lean
∀ {H A Q C B : Type} [inst : Fintype H] [inst_1 : Fintype Q] [inst_2 : Fintype C]
  (M : TensorFrontier.Cubic.Hardness.Sweeper H A Q C B) {head : List H} {body : List A} {n : ℕ}
  {u : List B},
  M.Computes n M.start (List.map M.read body) u →
    M.machine.eval (n * (body.length + 1) + 1 + head.length)
        (TensorFrontier.Cubic.Hardness.Sweeper.input head body) =
      some (List.map M.copy head ++ u)
```

54 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.tabulate.linear"></a>

### [`Cubic.Hardness.Tabulate.linear`](../TensorFrontier/TableProgram.lean#L20)

```lean
∀ {E S Z : Type} [inst : Fintype E] (a d : ℕ) (tags : List S) (field : S → E → List Z),
  tags ≠ [] →
    ∀ (n : ℕ) (s : TensorFrontier.Cubic.Hardness.Binary) (x : List (List E)),
      ∃
        t ≤
          TensorFrontier.Cubic.Hardness.timeBound (2 * tags.length + 2) 1
            (TensorFrontier.Cubic.Hardness.Tabulate.plain n s x).length,
        (TensorFrontier.Cubic.Hardness.Tabulate.machine a d tags field).eval t
            (TensorFrontier.Cubic.Hardness.Tabulate.plain n s x) =
          some (TensorFrontier.Cubic.Hardness.Tabulate.materialize a d tags field n s x)
```

89 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.tabulate.product"></a>

### [`Cubic.Hardness.Tabulate.product`](../TensorFrontier/HeaderScale.lean#L59)

```lean
∀ (a : ℕ) (s : TensorFrontier.Cubic.Hardness.Binary),
  TensorFrontier.Cubic.Hardness.numeral
      (TensorFrontier.Cubic.Hardness.Tabulate.write (Fin.last a) s) =
    (a + 1) * TensorFrontier.Cubic.Hardness.numeral s
```

24 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.any_constant_gap"></a>

### [`Cubic.Hardness.any_constant_gap`](../TensorFrontier/FixedGap.lean#L53)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
  (∃ k, TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.FixedSource k)) →
    ∃ k,
      0 < TensorFrontier.Cubic.Hardness.slack k 30 ∧
        TensorFrontier.Cubic.Hardness.DisjointAnswers
            (TensorFrontier.Cubic.Hardness.generalTriangle F m k) ∧
          TensorFrontier.Cubic.Hardness.NPHard
              (TensorFrontier.Cubic.Hardness.generalTriangle F m k) ∧
            ∀ g > 0,
              0 <
                  TensorFrontier.Cubic.Hardness.slack k
                    (TensorFrontier.Cubic.Girth.overhead
                      (TensorFrontier.Cubic.Girth.Words.State g)) ∧
                TensorFrontier.Cubic.Hardness.DisjointAnswers
                    (TensorFrontier.Cubic.Hardness.generalGirth F m k g) ∧
                  TensorFrontier.Cubic.Hardness.NPHard
                    (TensorFrontier.Cubic.Hardness.generalGirth F m k g)
```

683 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.block_inj"></a>

### [`Cubic.Hardness.block_inj`](../TensorFrontier/PortEncoding.lean#L31)

```lean
∀ {B : Type} {n : ℕ} (G H : TensorFrontier.Cubic.Network (Fin n × B)),
  TensorFrontier.Cubic.Hardness.block G = TensorFrontier.Cubic.Hardness.block H → G = H
```

17 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.count_size"></a>

### [`Cubic.Hardness.count_size`](../TensorFrontier/MatrixWords.lean#L55)

```lean
∀ {A : Type} {n : ℕ} (q : TensorFrontier.Cubic.Hardness.Parameter)
  (M : TensorFrontier.Cubic.Hardness.Blocks A n),
  (List.filterMap TensorFrontier.Cubic.Hardness.tally
        (TensorFrontier.Cubic.Hardness.encode q M)).length =
    n
```

14 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.fixed_disjoint"></a>

### [`Cubic.Hardness.fixed_disjoint`](../TensorFrontier/TransferRatio.lean#L72)

```lean
∀ (k : ℕ),
  TensorFrontier.Cubic.Hardness.DisjointAnswers (TensorFrontier.Cubic.Hardness.FixedSource k)
```

54 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.general_girth_map"></a>

### [`Cubic.Hardness.general_girth_map`](../TensorFrontier/FixedGap.lean#L37)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) {g : ℕ} (k : ℕ),
  0 < g →
    ∀ (w : List (TensorFrontier.Cubic.Hardness.Symbol (Fin 3))) (b : Bool),
      TensorFrontier.Cubic.Hardness.FixedSource k w b →
        TensorFrontier.Cubic.Hardness.generalGirth F m k g
          (List.map
            (TensorFrontier.Cubic.Hardness.convert
              (TensorFrontier.Cubic.Hardness.largeRule
                  (TensorFrontier.Cubic.Girth.Words.graph g)).letter)
            w)
          b
```

559 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.general_triangle_map"></a>

### [`Cubic.Hardness.general_triangle_map`](../TensorFrontier/FixedGap.lean#L27)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) (k : ℕ)
  (w : List (TensorFrontier.Cubic.Hardness.Symbol (Fin 3))) (b : Bool),
  TensorFrontier.Cubic.Hardness.FixedSource k w b →
    TensorFrontier.Cubic.Hardness.generalTriangle F m k
      (List.map
        (TensorFrontier.Cubic.Hardness.convert TensorFrontier.Cubic.Hardness.smallRule.letter) w)
      b
```

413 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.girth_hard"></a>

### [`Cubic.Hardness.girth_hard`](../TensorFrontier/CubicHardness.lean#L94)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) {g : ℕ},
  TensorFrontier.Cubic.Hardness.NPHard TensorFrontier.Cubic.Hardness.Source →
    0 < g →
      TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

589 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.girth_map"></a>

### [`Cubic.Hardness.girth_map`](../TensorFrontier/CubicHardness.lean#L70)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) {g : ℕ},
  0 < g →
    ∀ (w : List (TensorFrontier.Cubic.Hardness.Symbol (Fin 3))) (b : Bool),
      TensorFrontier.Cubic.Hardness.Source w b →
        TensorFrontier.Cubic.Hardness.GirthProblem F m g
          (List.map
            (TensorFrontier.Cubic.Hardness.convert
              (TensorFrontier.Cubic.Hardness.largeRule
                  (TensorFrontier.Cubic.Girth.Words.graph g)).letter)
            w)
          b
```

562 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.girth_random"></a>

### [`Cubic.Hardness.girth_random`](../TensorFrontier/RandomReduction.lean#L48)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
  TensorFrontier.Cubic.Hardness.RandomHard TensorFrontier.Cubic.Hardness.Source →
    ∀ {g : ℕ},
      0 < g →
        TensorFrontier.Cubic.Hardness.RandomHard
          (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

591 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.girth_unique"></a>

### [`Cubic.Hardness.girth_unique`](../TensorFrontier/CubicHardness.lean#L39)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) (g : ℕ),
  TensorFrontier.Cubic.Hardness.DisjointAnswers (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

145 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.large_word"></a>

### [`Cubic.Hardness.large_word`](../TensorFrontier/PortSchemes.lean#L48)

```lean
∀ {n : ℕ} (G : TensorFrontier.Cubic.Network (Fin n)) {X : Type}
  (D : TensorFrontier.Cubic.Girth.Plug X) (q : TensorFrontier.Cubic.Hardness.Parameter),
  List.map
      (TensorFrontier.Cubic.Hardness.convert (TensorFrontier.Cubic.Hardness.largeRule D).letter)
      (TensorFrontier.Cubic.Hardness.encode q (TensorFrontier.Cubic.Hardness.matrix G)) =
    TensorFrontier.Cubic.Hardness.encode q
      (TensorFrontier.Cubic.Hardness.block (TensorFrontier.Cubic.Girth.replace G D))
```

106 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.low_pos"></a>

### [`Cubic.Hardness.low_pos`](../TensorFrontier/MatrixWords.lean#L30)

```lean
∀ (q : TensorFrontier.Cubic.Hardness.Parameter), 0 < TensorFrontier.Cubic.Hardness.low q
```

5 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.matching"></a>

### [`Cubic.Hardness.matching`](../TensorFrontier/PortEncoding.lean#L38)

```lean
∀ {A : Type} {n m : ℕ} {p q : TensorFrontier.Cubic.Hardness.Parameter}
  {M : TensorFrontier.Cubic.Hardness.Blocks A n} {N : TensorFrontier.Cubic.Hardness.Blocks A m},
  TensorFrontier.Cubic.Hardness.encode p M = TensorFrontier.Cubic.Hardness.encode q N →
    n = m ∧ p = q
```

19 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.matrix_inj"></a>

### [`Cubic.Hardness.matrix_inj`](../TensorFrontier/PortEncoding.lean#L25)

```lean
∀ {n : ℕ} (G H : TensorFrontier.Cubic.Network (Fin n)),
  TensorFrontier.Cubic.Hardness.matrix G = TensorFrontier.Cubic.Hardness.matrix H → G = H
```

16 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.preserved"></a>

### [`Cubic.Hardness.preserved`](../TensorFrontier/TransferRatio.lean#L40)

```lean
∀ {n : ℕ} {p : TensorFrontier.Cubic.Hardness.Parameter} {c u : ℝ} {b : Bool} (k : ℕ),
  0 ≤ c →
    ↑n ≤ u →
      (if b = true then
          (1 + 4 * TensorFrontier.Cubic.Hardness.step k) * TensorFrontier.Cubic.Hardness.low p ≤ u
        else u ≤ TensorFrontier.Cubic.Hardness.low p) →
        TensorFrontier.Cubic.Hardness.Robust (TensorFrontier.Cubic.Hardness.trial k c) n p
          (TensorFrontier.Cubic.Hardness.slack k c) (c * ↑n + u) b
```

15 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.recover"></a>

### [`Cubic.Hardness.recover`](../TensorFrontier/MatrixWords.lean#L60)

```lean
∀ {A : Type} {n : ℕ} (q : TensorFrontier.Cubic.Hardness.Parameter)
  (M : TensorFrontier.Cubic.Hardness.Blocks A n),
  (List.filterMap (TensorFrontier.Cubic.Hardness.select true)
        (TensorFrontier.Cubic.Hardness.encode q M),
      List.filterMap (TensorFrontier.Cubic.Hardness.select false)
        (TensorFrontier.Cubic.Hardness.encode q M)) =
    q
```

14 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.small_step"></a>

### [`Cubic.Hardness.small_step`](../TensorFrontier/TransferRatio.lean#L23)

```lean
∀ {R : ℝ}, 1 < R → ∃ k, 1 + 4 * TensorFrontier.Cubic.Hardness.step k ≤ R
```

3 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.small_word"></a>

### [`Cubic.Hardness.small_word`](../TensorFrontier/PortSchemes.lean#L25)

```lean
∀ {n : ℕ} (G : TensorFrontier.Cubic.Network (Fin n))
  (q : TensorFrontier.Cubic.Hardness.Parameter),
  List.map (TensorFrontier.Cubic.Hardness.convert TensorFrontier.Cubic.Hardness.smallRule.letter)
      (TensorFrontier.Cubic.Hardness.encode q (TensorFrontier.Cubic.Hardness.matrix G)) =
    TensorFrontier.Cubic.Hardness.encode q (TensorFrontier.Cubic.Hardness.block G.inflate)
```

64 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.source_disjoint"></a>

### [`Cubic.Hardness.source_disjoint`](../TensorFrontier/CutPromise.lean#L30)

```lean
TensorFrontier.Cubic.Hardness.DisjointAnswers TensorFrontier.Cubic.Hardness.Source
```

56 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.target_disjoint"></a>

### [`Cubic.Hardness.target_disjoint`](../TensorFrontier/CutPromise.lean#L87)

```lean
∀ {B : Type} [inst : Fintype B] (F : Type u_1) [inst_1 : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure) (adm : TensorFrontier.Cubic.Hardness.Class B)
  (cmp : TensorFrontier.Cubic.Hardness.Comparison) {ε : ℝ},
  0 < ε →
    TensorFrontier.Cubic.Hardness.DisjointAnswers
      (TensorFrontier.Cubic.Hardness.Target B F m adm cmp ε)
```

101 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.hardness.triangle_hard"></a>

### [`Cubic.Hardness.triangle_hard`](../TensorFrontier/CubicHardness.lean#L91)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
  TensorFrontier.Cubic.Hardness.NPHard TensorFrontier.Cubic.Hardness.Source →
    TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.TriangleProblem F m)
```

444 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.triangle_map"></a>

### [`Cubic.Hardness.triangle_map`](../TensorFrontier/CubicHardness.lean#L55)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure)
  (w : List (TensorFrontier.Cubic.Hardness.Symbol (Fin 3))) (b : Bool),
  TensorFrontier.Cubic.Hardness.Source w b →
    TensorFrontier.Cubic.Hardness.TriangleProblem F m
      (List.map
        (TensorFrontier.Cubic.Hardness.convert TensorFrontier.Cubic.Hardness.smallRule.letter) w)
      b
```

417 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.triangle_random"></a>

### [`Cubic.Hardness.triangle_random`](../TensorFrontier/RandomReduction.lean#L45)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
  TensorFrontier.Cubic.Hardness.RandomHard TensorFrontier.Cubic.Hardness.Source →
    TensorFrontier.Cubic.Hardness.RandomHard (TensorFrontier.Cubic.Hardness.TriangleProblem F m)
```

446 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.hardness.triangle_unique"></a>

### [`Cubic.Hardness.triangle_unique`](../TensorFrontier/CubicHardness.lean#L36)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
  TensorFrontier.Cubic.Hardness.DisjointAnswers
    (TensorFrontier.Cubic.Hardness.TriangleProblem F m)
```

126 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.cat_eq"></a>

### [`Cubic.Network.cat_eq`](../TensorFrontier/CubicEquality.lean#L80)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V] [Nonempty V],
  G.inflate.kappa = 30 * ↑(Fintype.card V) + G.maxCut
```

128 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.copies_cut"></a>

### [`Cubic.Network.copies_cut`](../TensorFrontier/CutCopies.lean#L37)

```lean
∀ {V : Type} (H : TensorFrontier.Cubic.Network V) (r : ℕ) [inst : Fintype V],
  (H.copies r).maxCut = ↑r * H.maxCut
```

23 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.copies_value"></a>

### [`Cubic.Network.copies_value`](../TensorFrontier/CutCopies.lean#L32)

```lean
∀ {V : Type} (H : TensorFrontier.Cubic.Network V) (r : ℕ) [inst : Fintype V]
  (a : Fin r × V → Bool), (H.copies r).value a = ∑ i, H.value fun v => a (i, v)
```

17 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.cut_eq"></a>

### [`Cubic.Network.cut_eq`](../TensorFrontier/CubicEquality.lean#L77)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V] [Nonempty V],
  G.inflate.maxCut = 30 * ↑(Fintype.card V) + G.maxCut
```

125 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.dense"></a>

### [`Cubic.Network.dense`](../TensorFrontier/CutDensity.lean#L72)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V], ↑(Fintype.card V) ≤ G.maxCut
```

27 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.dimension"></a>

### [`Cubic.Network.dimension`](../TensorFrontier/CubicRanks.lean#L41)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [Fintype V] {n : ℕ}
  (e : Fin n ≃ V × TensorFrontier.Cubic.Node) (i : Fin n),
  Fintype.card (TensorFrontier.Leg (G.inflate.edge e) 2 i) = 8
```

55 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.gap"></a>

### [`Cubic.Network.gap`](../TensorFrontier/CubicGap.lean#L77)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V] {a low v : ℝ} [Nonempty V]
  {n : ℕ} (F : Type u_1) [inst_2 : Field F] (e : Fin n ≃ V × TensorFrontier.Cubic.Node),
  v = G.inflate.maxCut ∨
      v = G.inflate.kappa ∨
        v = G.inflate.kappaP ∨
          v = G.inflate.exponent F e ∨
            v =
                TensorFrontier.Cubic.Relax.rate
                  (TensorFrontier.Cubic.Relax.supportRank (G.inflate.tensor F e)) ∨
              v =
                  TensorFrontier.Cubic.Relax.rate
                    (TensorFrontier.Cubic.Relax.borderRank (G.inflate.tensor F e)) ∨
                v =
                  TensorFrontier.Cubic.Relax.rate
                    (TensorFrontier.Cubic.Relax.borderSupportRank (G.inflate.tensor F e)) →
    TensorFrontier.Cubic.Relative a v →
      0 < low →
        (G.maxCut ≤ low → ¬TensorFrontier.Cubic.Network.decideHigh (Fintype.card V) a low) ∧
          (TensorFrontier.Cubic.ratio * low ≤ G.maxCut →
            TensorFrontier.Cubic.Network.decideHigh (Fintype.card V) a low)
```

341 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.network.limit_of_within"></a>

### [`Cubic.Network.limit_of_within`](../TensorFrontier/GraphLimits.lean#L43)

```lean
∀ {V : Type} [inst : Fintype V] [Nonempty V] {n : ℕ} (G : TensorFrontier.Cubic.Network V)
  (F : Type u_2) [inst_2 : Field F] (e : Fin n ≃ V × TensorFrontier.Cubic.Node)
  {R : ℕ → ℕ → Prop},
  TensorFrontier.Cubic.Relax.Within (G.inflate.tensor F e) R →
    Filter.Tendsto (fun s => Real.logb 2 ↑(TensorFrontier.Cubic.Relax.cost R s) / ↑s) Filter.atTop
      (nhds G.result)
```

313 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.network.limits"></a>

### [`Cubic.Network.limits`](../TensorFrontier/GraphLimits.lean#L64)

```lean
∀ {V : Type} [inst : Fintype V] [Nonempty V] {n : ℕ} (G : TensorFrontier.Cubic.Network V)
  (F : Type u_2) [inst_2 : Field F] (e : Fin n ≃ V × TensorFrontier.Cubic.Node),
  have T := G.inflate.tensor F e;
  ∀
    R ∈
      {TensorFrontier.Cubic.Relax.supportRank T, TensorFrontier.Cubic.Relax.borderRank T,
        TensorFrontier.Cubic.Relax.borderSupportRank T, fun s r => (T.power s).RankLE r},
    Filter.Tendsto (fun s => Real.logb 2 ↑(TensorFrontier.Cubic.Relax.cost R s) / ↑s) Filter.atTop
      (nhds (30 * ↑(Fintype.card V) + G.maxCut))
```

325 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.network.ptolemy_eq"></a>

### [`Cubic.Network.ptolemy_eq`](../TensorFrontier/CubicEquality.lean#L83)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V] [Nonempty V],
  G.inflate.kappaP = 30 * ↑(Fintype.card V) + G.maxCut
```

128 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.rank_eq"></a>

### [`Cubic.Network.rank_eq`](../TensorFrontier/CubicLower.lean#L56)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V] {n : ℕ} (F : Type u_3)
  [inst_1 : Field F] [Nonempty V] (e : Fin n ≃ V × TensorFrontier.Cubic.Node),
  G.inflate.exponent F e = 30 * ↑(Fintype.card V) + G.maxCut
```

296 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.network.rank_exponents"></a>

### [`Cubic.Network.rank_exponents`](../TensorFrontier/CubicRanks.lean#L31)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V] {n : ℕ} [Nonempty V]
  (F : Type u_1) [inst_2 : Field F] (e : Fin n ≃ V × TensorFrontier.Cubic.Node),
  G.inflate.exponent F e = G.result ∧
    TensorFrontier.Cubic.Relax.rate
          (TensorFrontier.Cubic.Relax.supportRank (G.inflate.tensor F e)) =
        G.result ∧
      TensorFrontier.Cubic.Relax.rate
            (TensorFrontier.Cubic.Relax.borderRank (G.inflate.tensor F e)) =
          G.result ∧
        TensorFrontier.Cubic.Relax.rate
            (TensorFrontier.Cubic.Relax.borderSupportRank (G.inflate.tensor F e)) =
          G.result
```

313 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.network.relative"></a>

### [`Cubic.Network.relative`](../TensorFrontier/CubicGap.lean#L58)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V] {a v : ℝ},
  v = G.result →
    TensorFrontier.Cubic.Relative a v →
      |TensorFrontier.Cubic.Network.subtract (Fintype.card V) a - G.maxCut| ≤
        31 / 10000 * G.maxCut
```

35 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.simple"></a>

### [`Cubic.Network.simple`](../TensorFrontier/Inflation.lean#L114)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V), G.inflate.Simple
```

43 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.three"></a>

### [`Cubic.Network.three`](../TensorFrontier/CubicNetwork.lean#L48)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V) [inst : Fintype V],
  G.Simple → ∀ (v : V), Fintype.card { u // G.Adj v u } = 3
```

8 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.network.triangle_free"></a>

### [`Cubic.Network.triangle_free`](../TensorFrontier/TriangleFree.lean#L56)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Network V), G.inflate.TriangleFree
```

34 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.amp.rim.matching"></a>

### [`Cubic.Parity.Amp.Rim.matching`](../TensorFrontier/RimExpansion.lean#L50)

```lean
∀ {C I U : Type} [inst : Fintype C] [inst_1 : Fintype I] [inst_2 : Fintype U] {d : ℕ}
  (R : TensorFrontier.Cubic.Parity.Amp.Rim C I U),
  100 ≤ d →
    Fintype.card C = 2 * d →
      Fintype.card U = 12 * d →
        R.spaced →
          ∃ π,
            ∀ (a : C ⊕ I → Bool),
              (TensorFrontier.Cubic.Parity.Amp.ones fun c => a (Sum.inl c)) ≤ R.fee π a ∨
                (TensorFrontier.Cubic.Parity.Amp.ones fun c => !a (Sum.inl c)) ≤ R.fee π a
```

69 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.amp.amplifier"></a>

### [`Cubic.Parity.Amp.amplifier`](../TensorFrontier/Amplifier.lean#L39)

```lean
∀ (X : Type) [inst : Fintype X],
  100 ≤ Fintype.card X →
    ∃ A,
      (∀
          (v :
            TensorFrontier.Cubic.Parity.Amp.Row X ⊕
              TensorFrontier.Cubic.Parity.Amp.Inner (TensorFrontier.Cubic.Parity.Amp.Row X)),
          TensorFrontier.Cubic.Parity.Amp.side (A.rim v) =
            !TensorFrontier.Cubic.Parity.Amp.side v) ∧
        (∀ (i : TensorFrontier.Cubic.Parity.Amp.Inner (TensorFrontier.Cubic.Parity.Amp.Row X)),
            TensorFrontier.Cubic.Parity.Amp.side (Sum.inr (A.extra i)) =
              !TensorFrontier.Cubic.Parity.Amp.side (Sum.inr i)) ∧
          ∀
            (a :
              TensorFrontier.Cubic.Parity.Amp.Row X ⊕
                  TensorFrontier.Cubic.Parity.Amp.Inner (TensorFrontier.Cubic.Parity.Amp.Row X) →
                Bool),
            ∃ b, ∑ c, TensorFrontier.Cubic.bit (a (Sum.inl c)) b ≤ A.score a
```

137 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.amp.ratio"></a>

### [`Cubic.Parity.Amp.ratio`](../TensorFrontier/RimRatio.lean#L63)

```lean
∀ {d p : ℕ},
  100 ≤ d →
    p < d → 2 * ↑((38 * d).choose p) ≤ 1 / 512 * (19 / 20) ^ p * ↑((12 * d).choose (3 * (p + 2)))
```

16 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.bounded.compile"></a>

### [`Cubic.Parity.Bounded.compile`](../TensorFrontier/OccurrenceWord.lean#L56)

```lean
∀ {B n r ℓ : ℕ} (h : B.factorial ∣ r) (P : TensorFrontier.Cubic.Parity.Bounded B n)
  (p : TensorFrontier.Cubic.Hardness.Parameter),
  List.map (TensorFrontier.Cubic.Parity.Bounded.convert h) (P.padded r ℓ p) =
    (TensorFrontier.Cubic.Parity.Bounded.copy h P).word ℓ p
```

90 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.bounded.lower"></a>

### [`Cubic.Parity.Bounded.lower`](../TensorFrontier/OccurrenceScore.lean#L46)

```lean
∀ {B n r : ℕ} (h : B.factorial ∣ r) (P : TensorFrontier.Cubic.Parity.Bounded B n)
  (u : P.Key → Bool),
  (TensorFrontier.Cubic.Parity.Bounded.copy h P).satisfied (P.constant u) = 4 * ↑r * P.total u
```

45 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.bounded.numerical"></a>

### [`Cubic.Parity.Bounded.numerical`](../TensorFrontier/ParityHardness.lean#L53)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
  TensorFrontier.Cubic.Parity.Bounded.HastadInput →
    TensorFrontier.Cubic.Hardness.DisjointAnswers
        (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
      TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
        ∀ g > 0,
          TensorFrontier.Cubic.Hardness.DisjointAnswers
              (TensorFrontier.Cubic.Hardness.GirthProblem F m g) ∧
            TensorFrontier.Cubic.Hardness.NPHard
              (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

1150 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.bounded.regularize"></a>

### [`Cubic.Parity.Bounded.regularize`](../TensorFrontier/OccurrenceGap.lean#L58)

```lean
TensorFrontier.Cubic.Parity.Bounded.HastadInput →
  ∀ (ℓ : ℕ) (c : ℚ), 0 < c → TensorFrontier.Cubic.Parity.ParityHardness ℓ c
```

155 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.bounded.six_checker"></a>

### [`Cubic.Parity.Bounded.six_checker`](../TensorFrontier/OccurrenceGap.lean#L71)

```lean
TensorFrontier.Cubic.Parity.Bounded.HastadInput →
  TensorFrontier.Cubic.Parity.WheelExistence 6 →
    ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
      TensorFrontier.Cubic.Hardness.DisjointAnswers
          (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
        TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
          ∀ g > 0,
            TensorFrontier.Cubic.Hardness.DisjointAnswers
                (TensorFrontier.Cubic.Hardness.GirthProblem F m g) ∧
              TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

1018 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.bounded.sound"></a>

### [`Cubic.Parity.Bounded.sound`](../TensorFrontier/OccurrenceScore.lean#L51)

```lean
∀ {B n r : ℕ} (h : B.factorial ∣ r) (P : TensorFrontier.Cubic.Parity.Bounded B n)
  (a : Fin (n * 4) → Bool) (c : ℝ),
  (∀ (u : P.Key → Bool), P.total u ≤ c) →
    (TensorFrontier.Cubic.Parity.Bounded.copy h P).satisfied a ≤ 4 * ↑r * c
```

43 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.bounded.sum_scores"></a>

### [`Cubic.Parity.Bounded.sum_scores`](../TensorFrontier/OccurrenceScore.lean#L39)

```lean
∀ {B n r : ℕ} (h : B.factorial ∣ r) (P : TensorFrontier.Cubic.Parity.Bounded B n)
  (a : Fin (n * 4) → Bool),
  (TensorFrontier.Cubic.Parity.Bounded.copy h P).satisfied a =
    ∑ t, P.total (TensorFrontier.Cubic.Parity.Bounded.assignment h P a t)
```

42 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.form.card_points"></a>

### [`Cubic.Parity.Form.card_points`](../TensorFrontier/ParitySystem.lean#L38)

```lean
∀ {X : Type} {r ℓ : ℕ} [inst : Fintype X],
  Fintype.card (TensorFrontier.Cubic.Parity.Point X r ℓ) =
    TensorFrontier.Cubic.Parity.order ℓ * Fintype.card X * r
```

10 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.form.maximum"></a>

### [`Cubic.Parity.Form.maximum`](../TensorFrontier/ParityMaximum.lean#L44)

```lean
∀ {X : Type} [inst : Fintype X] {r ℓ : ℕ} (P : TensorFrontier.Cubic.Parity.Form X r)
  (W : TensorFrontier.Cubic.Parity.Wheel r ℓ),
  ∃ a,
    (∀ (z : X → Bool), P.satisfied z ≤ P.satisfied a) ∧
      (P.graph W).maxCut =
        TensorFrontier.Cubic.Parity.baseScore ℓ * TensorFrontier.Cubic.Parity.Form.count X r +
          2 * P.satisfied a
```

201 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.form.translated"></a>

### [`Cubic.Parity.Form.translated`](../TensorFrontier/ParityProgram.lean#L48)

```lean
∀ {n r ℓ : ℕ} (P : TensorFrontier.Cubic.Parity.Form (Fin n) r)
  (W : TensorFrontier.Cubic.Parity.Wheel r ℓ) (p : TensorFrontier.Cubic.Hardness.Parameter),
  List.map (TensorFrontier.Cubic.Parity.translate W) (P.word ℓ p) =
    TensorFrontier.Cubic.Hardness.encode p (TensorFrontier.Cubic.Hardness.matrix (P.numbered W))
```

133 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.boundedcover.accuracy"></a>

### [`Cubic.Parity.Projection.BoundedCover.accuracy`](../TensorFrontier/CoverAccuracy.lean#L31)

```lean
TensorFrontier.Cubic.Parity.Projection.BoundedCover →
  ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) (δ : ℕ → ℝ),
    TensorFrontier.Cubic.Parity.Budget δ →
      TensorFrontier.Cubic.Hardness.DisjointAnswers
          (TensorFrontier.Cubic.Parity.Projection.triangle F m δ) ∧
        TensorFrontier.Cubic.Hardness.NPHard
            (TensorFrontier.Cubic.Parity.Projection.triangle F m δ) ∧
          ∀ g > 0,
            TensorFrontier.Cubic.Hardness.DisjointAnswers
                (TensorFrontier.Cubic.Parity.Projection.atGirth F m δ g) ∧
              TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Parity.Projection.atGirth F m δ g)
```

1605 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.boundedcover.additive"></a>

### [`Cubic.Parity.Projection.BoundedCover.additive`](../TensorFrontier/CoverAccuracy.lean#L37)

```lean
TensorFrontier.Cubic.Parity.Projection.BoundedCover →
  ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) (η : ℝ),
    TensorFrontier.Cubic.Hardness.DisjointAnswers
        (TensorFrontier.Cubic.Parity.Projection.triangle F m fun x => η) ∧
      TensorFrontier.Cubic.Hardness.NPHard
          (TensorFrontier.Cubic.Parity.Projection.triangle F m fun x => η) ∧
        ∀ g > 0,
          TensorFrontier.Cubic.Hardness.DisjointAnswers
              (TensorFrontier.Cubic.Parity.Projection.atGirth F m (fun x => η) g) ∧
            TensorFrontier.Cubic.Hardness.NPHard
              (TensorFrontier.Cubic.Parity.Projection.atGirth F m (fun x => η) g)
```

1607 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.boundedcover.numerical"></a>

### [`Cubic.Parity.Projection.BoundedCover.numerical`](../TensorFrontier/CoverAccuracy.lean#L26)

```lean
TensorFrontier.Cubic.Parity.Projection.BoundedCover →
  ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
    TensorFrontier.Cubic.Hardness.DisjointAnswers
        (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
      TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
        ∀ g > 0,
          TensorFrontier.Cubic.Hardness.DisjointAnswers
              (TensorFrontier.Cubic.Hardness.GirthProblem F m g) ∧
            TensorFrontier.Cubic.Hardness.NPHard
              (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

1597 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.edgelist.ports.bijective"></a>

### [`Cubic.Parity.Projection.EdgeList.Ports.bijective`](../TensorFrontier/EdgePorts.lean#L78)

```lean
∀ {n w D : ℕ} (f : Fin n → TensorFrontier.Cubic.Parity.Projection.EdgeList.Address w)
  (bound :
    ∀ (a : TensorFrontier.Cubic.Parity.Projection.EdgeList.Address w),
      TensorFrontier.Cubic.Parity.Projection.EdgeList.degree f a ≤ D),
  Function.Bijective (TensorFrontier.Cubic.Parity.Projection.EdgeList.Ports.arrange f bound)
```

24 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.source"></a>

### [`Cubic.Parity.Projection.EdgeList.Source`](../TensorFrontier/EdgeSource.lean#L64)

```lean
Prop
```

50 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.source.accuracy"></a>

### [`Cubic.Parity.Projection.EdgeList.Source.accuracy`](../TensorFrontier/EdgeAccuracy.lean#L22)

```lean
TensorFrontier.Cubic.Parity.Projection.EdgeList.Source →
  ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) (δ : ℕ → ℝ),
    TensorFrontier.Cubic.Parity.Budget δ →
      TensorFrontier.Cubic.Hardness.DisjointAnswers
          (TensorFrontier.Cubic.Parity.Projection.triangle F m δ) ∧
        TensorFrontier.Cubic.Hardness.NPHard
            (TensorFrontier.Cubic.Parity.Projection.triangle F m δ) ∧
          ∀ g > 0,
            TensorFrontier.Cubic.Hardness.DisjointAnswers
                (TensorFrontier.Cubic.Parity.Projection.atGirth F m δ g) ∧
              TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Parity.Projection.atGirth F m δ g)
```

1894 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.edgelist.source.additive"></a>

### [`Cubic.Parity.Projection.EdgeList.Source.additive`](../TensorFrontier/EdgeAccuracy.lean#L28)

```lean
TensorFrontier.Cubic.Parity.Projection.EdgeList.Source →
  ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) (η : ℝ),
    TensorFrontier.Cubic.Hardness.DisjointAnswers
        (TensorFrontier.Cubic.Parity.Projection.triangle F m fun x => η) ∧
      TensorFrontier.Cubic.Hardness.NPHard
          (TensorFrontier.Cubic.Parity.Projection.triangle F m fun x => η) ∧
        ∀ g > 0,
          TensorFrontier.Cubic.Hardness.DisjointAnswers
              (TensorFrontier.Cubic.Parity.Projection.atGirth F m (fun x => η) g) ∧
            TensorFrontier.Cubic.Hardness.NPHard
              (TensorFrontier.Cubic.Parity.Projection.atGirth F m (fun x => η) g)
```

1896 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.edgelist.source.bounded"></a>

### [`Cubic.Parity.Projection.EdgeList.Source.bounded`](../TensorFrontier/EdgeBridge.lean#L57)

```lean
TensorFrontier.Cubic.Parity.Projection.EdgeList.Source →
  TensorFrontier.Cubic.Parity.Projection.BoundedCover
```

451 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.source.numerical"></a>

### [`Cubic.Parity.Projection.EdgeList.Source.numerical`](../TensorFrontier/EdgeAccuracy.lean#L17)

```lean
TensorFrontier.Cubic.Parity.Projection.EdgeList.Source →
  ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
    TensorFrontier.Cubic.Hardness.DisjointAnswers
        (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
      TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
        ∀ g > 0,
          TensorFrontier.Cubic.Hardness.DisjointAnswers
              (TensorFrontier.Cubic.Hardness.GirthProblem F m g) ∧
            TensorFrontier.Cubic.Hardness.NPHard
              (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

1886 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.edgelist.annotation_time"></a>

### [`Cubic.Parity.Projection.EdgeList.annotation_time`](../TensorFrontier/EdgeAnnotate.lean#L74)

```lean
∀ {n w : ℕ} {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : DecidableEq X] (D : ℕ)
  (G : TensorFrontier.Cubic.Parity.Projection.EdgeList.Graph n w X Y),
  ∃
    t ≤
      TensorFrontier.Cubic.Hardness.timeBound 5 2
        (TensorFrontier.Cubic.Parity.Projection.EdgeList.encode G G.map).length,
    ((TensorFrontier.Cubic.Parity.Projection.EdgeList.annotate D (X → Y)).sweeper
              Sum.inl).machine.eval
        t (TensorFrontier.Cubic.Parity.Projection.EdgeList.encode G G.map) =
      some
        (TensorFrontier.Cubic.Parity.Projection.EdgeList.encode G
          (TensorFrontier.Cubic.Parity.Projection.EdgeList.data D G))
```

214 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.correct"></a>

### [`Cubic.Parity.Projection.EdgeList.correct`](../TensorFrontier/EdgeInterpretation.lean#L43)

```lean
∀ {n w D : ℕ} {X Y : Type} (G : TensorFrontier.Cubic.Parity.Projection.EdgeList.Graph n w X Y)
  (h : TensorFrontier.Cubic.Parity.Projection.EdgeList.degreeBound G D) [Nonempty X] [Nonempty Y]
  (b : Bool),
  (if b = true then TensorFrontier.Cubic.Parity.Projection.EdgeList.perfect G
    else TensorFrontier.Cubic.Parity.Projection.EdgeList.small G) →
    if b = true then (TensorFrontier.Cubic.Parity.Projection.EdgeList.game G h).perfect
    else (TensorFrontier.Cubic.Parity.Projection.EdgeList.game G h).small
```

57 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.correct_view"></a>

### [`Cubic.Parity.Projection.EdgeList.correct_view`](../TensorFrontier/EdgeConvert.lean#L39)

```lean
∀ {D n w : ℕ} {X Y : Type} (G : TensorFrontier.Cubic.Parity.Projection.EdgeList.Graph n w X Y)
  (hd : TensorFrontier.Cubic.Parity.Projection.EdgeList.degreeBound G D) (x y : Fin n),
  TensorFrontier.Cubic.Parity.Projection.EdgeList.view
      (TensorFrontier.Cubic.Parity.Projection.EdgeList.data D G x)
      (TensorFrontier.Cubic.Parity.Projection.EdgeList.data D G y)
      (TensorFrontier.Cubic.Hardness.Rows.agree x y
        (TensorFrontier.Cubic.Parity.Projection.EdgeList.cols G)) =
    (TensorFrontier.Cubic.Parity.Projection.EdgeList.game G hd).view x y
```

90 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.disjoint"></a>

### [`Cubic.Parity.Projection.EdgeList.disjoint`](../TensorFrontier/EdgeBridge.lean#L53)

```lean
∀ (D k : ℕ),
  TensorFrontier.Cubic.Hardness.DisjointAnswers
    (TensorFrontier.Cubic.Parity.Projection.EdgeList.problem D k)
```

361 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.fixed_hard"></a>

### [`Cubic.Parity.Projection.EdgeList.fixed_hard`](../TensorFrontier/EdgeAlphabet.lean#L72)

```lean
∀ {D k : ℕ},
  TensorFrontier.Cubic.Hardness.NPHard
      (TensorFrontier.Cubic.Parity.Projection.EdgeList.problem D k) →
    TensorFrontier.Cubic.Hardness.NPHard
      (TensorFrontier.Cubic.Parity.Projection.EdgeList.fixed D k)
```

73 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.problem"></a>

### [`Cubic.Parity.Projection.EdgeList.problem`](../TensorFrontier/EdgeSource.lean#L60)

```lean
ℕ →
  (k : ℕ) →
    TensorFrontier.Cubic.Hardness.Problem
      (TensorFrontier.Cubic.Parity.Projection.EdgeList.Letter
        (TensorFrontier.Cubic.Parity.Projection.EdgeList.Tables k))
```

30 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.edgelist.table_time"></a>

### [`Cubic.Parity.Projection.EdgeList.table_time`](../TensorFrontier/EdgeConvert.lean#L78)

```lean
∀ {D n w : ℕ} {X Y : Type} (G : TensorFrontier.Cubic.Parity.Projection.EdgeList.Graph n w X Y)
  (hd : TensorFrontier.Cubic.Parity.Projection.EdgeList.degreeBound G D) [inst : Fintype X]
  [inst_1 : Fintype Y] [inst_2 : DecidableEq X],
  ∃
    t ≤
      TensorFrontier.Cubic.Hardness.timeBound 5 2
        (TensorFrontier.Cubic.Parity.Projection.EdgeList.encode G
            (TensorFrontier.Cubic.Parity.Projection.EdgeList.data D G)).length,
    ((TensorFrontier.Cubic.Parity.Projection.EdgeList.tabulate D X Y).sweeper
              TensorFrontier.Cubic.Parity.Projection.EdgeList.writeHead).machine.eval
        t
        (TensorFrontier.Cubic.Parity.Projection.EdgeList.encode G
          (TensorFrontier.Cubic.Parity.Projection.EdgeList.data D G)) =
      some (TensorFrontier.Cubic.Parity.Projection.EdgeList.game G hd).raw
```

267 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.game.completeness"></a>

### [`Cubic.Parity.Projection.Game.completeness`](../TensorFrontier/ProjectionGame.lean#L45)

```lean
∀ {D n : ℕ} {X Y : Type} (G : TensorFrontier.Cubic.Parity.Projection.Game D n X Y)
  [inst : Fintype X] [inst_1 : Fintype Y], G.perfect → ∃ a b, G.tested a b = 999 / 1000 * ↑n
```

58 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.game.expand_time"></a>

### [`Cubic.Parity.Projection.Game.expand_time`](../TensorFrontier/GameExpansion.lean#L35)

```lean
∀ {D n : ℕ} {X Y : Type} (G : TensorFrontier.Cubic.Parity.Projection.Game D n X Y)
  [inst : Fintype X] [inst_1 : Fintype Y] (a b c u v : ℕ),
  0 < a →
    0 < b →
      0 < c →
        ∃
          t ≤
            TensorFrontier.Cubic.Hardness.timeBound
              (2 * (TensorFrontier.Cubic.Parity.Projection.addresses a b c).length + 2) 1
              G.raw.length,
          (TensorFrontier.Cubic.Hardness.Tabulate.machine u v
                  (TensorFrontier.Cubic.Parity.Projection.addresses a b c)
                  TensorFrontier.Cubic.Parity.Projection.Game.tile).eval
              t G.raw =
            some (G.word a b c (TensorFrontier.Cubic.Parity.Projection.Game.param u v n))
```

128 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.game.incompatible"></a>

### [`Cubic.Parity.Projection.Game.incompatible`](../TensorFrontier/GameValidity.lean#L46)

```lean
∀ {D n m : ℕ} {X Y : Type} (G : TensorFrontier.Cubic.Parity.Projection.Game D n X Y)
  (H : TensorFrontier.Cubic.Parity.Projection.Game D m X Y),
  0 < n → G.raw = H.raw → G.perfect → H.small → False
```

55 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.game.perfect_fraction"></a>

### [`Cubic.Parity.Projection.Game.perfect_fraction`](../TensorFrontier/ProjectionWord.lean#L26)

```lean
∀ {D n : ℕ} {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y]
  (G : TensorFrontier.Cubic.Parity.Projection.Game D n X Y),
  G.perfect →
    ∃ x,
      G.equations.total x = 999 / 1000 * ↑(n * TensorFrontier.Cubic.Parity.Projection.amount X Y)
```

120 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.game.recover_view"></a>

### [`Cubic.Parity.Projection.Game.recover_view`](../TensorFrontier/RecoverGame.lean#L57)

```lean
∀ {D n : ℕ} {X Y : Type} (G : TensorFrontier.Cubic.Parity.Projection.Game D n X Y)
  {H : TensorFrontier.Cubic.Parity.Projection.Game D n X Y},
  G.raw = H.raw → ∀ (e f : Fin n), G.view e f = H.view e f
```

45 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.game.small_fraction"></a>

### [`Cubic.Parity.Projection.Game.small_fraction`](../TensorFrontier/ProjectionWord.lean#L32)

```lean
∀ {D n : ℕ} {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y]
  (G : TensorFrontier.Cubic.Parity.Projection.Game D n X Y) [Nonempty X] [Nonempty Y],
  G.small →
    ∀ (x : G.equations.Key → Bool),
      G.equations.total x ≤ 501 / 1000 * ↑(n * TensorFrontier.Cubic.Parity.Projection.amount X Y)
```

177 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.game.soundness"></a>

### [`Cubic.Parity.Projection.Game.soundness`](../TensorFrontier/ProjectionGame.lean#L54)

```lean
∀ {D n : ℕ} {X Y : Type} (G : TensorFrontier.Cubic.Parity.Projection.Game D n X Y)
  [inst : Fintype X] [inst_1 : Fintype Y] [Nonempty X] [Nonempty Y],
  G.small → ∀ (a : G.Target) (b : G.Source), G.tested a b ≤ 501 / 1000 * ↑n
```

118 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.game.translate"></a>

### [`Cubic.Parity.Projection.Game.translate`](../TensorFrontier/ProjectionWord.lean#L17)

```lean
∀ {D n : ℕ} {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y]
  (G : TensorFrontier.Cubic.Parity.Projection.Game D n X Y) (r ℓ : ℕ)
  (p : TensorFrontier.Cubic.Hardness.Parameter),
  List.map TensorFrontier.Cubic.Parity.Projection.translateInput
      (G.word (TensorFrontier.Cubic.Parity.Projection.amount X Y) 4
        (TensorFrontier.Cubic.Parity.Projection.block r ℓ) p) =
    G.equations.padded r ℓ p
```

157 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.accuracy"></a>

### [`Cubic.Parity.Projection.accuracy`](../TensorFrontier/ProjectionAccuracy.lean#L53)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure) (δ : ℕ → ℝ),
  TensorFrontier.Cubic.Parity.Projection.LabelCoverInput →
    TensorFrontier.Cubic.Parity.Budget δ →
      TensorFrontier.Cubic.Hardness.DisjointAnswers
          (TensorFrontier.Cubic.Parity.Projection.triangle F m δ) ∧
        TensorFrontier.Cubic.Hardness.NPHard
            (TensorFrontier.Cubic.Parity.Projection.triangle F m δ) ∧
          ∀ g > 0,
            TensorFrontier.Cubic.Hardness.DisjointAnswers
                (TensorFrontier.Cubic.Parity.Projection.atGirth F m δ g) ∧
              TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Parity.Projection.atGirth F m δ g)
```

1397 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.additive"></a>

### [`Cubic.Parity.Projection.additive`](../TensorFrontier/ProjectionAccuracy.lean#L65)

```lean
∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
  TensorFrontier.Cubic.Parity.Projection.LabelCoverInput →
    ∀ (η : ℝ),
      TensorFrontier.Cubic.Hardness.DisjointAnswers
          (TensorFrontier.Cubic.Parity.Projection.triangle F m fun x => η) ∧
        TensorFrontier.Cubic.Hardness.NPHard
            (TensorFrontier.Cubic.Parity.Projection.triangle F m fun x => η) ∧
          ∀ g > 0,
            TensorFrontier.Cubic.Hardness.DisjointAnswers
                (TensorFrontier.Cubic.Parity.Projection.atGirth F m (fun x => η) g) ∧
              TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Parity.Projection.atGirth F m (fun x => η) g)
```

1399 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.bias"></a>

### [`Cubic.Parity.Projection.bias`](../TensorFrontier/QueryBias.lean#L54)

```lean
∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (π : X → Y)
  (a : TensorFrontier.Cubic.Parity.Projection.Table Y)
  (b : TensorFrontier.Cubic.Parity.Projection.Table X),
  (Finset.univ.expect fun q => TensorFrontier.Cubic.Parity.Projection.product π a b q) =
    ∑ t, TensorFrontier.Cubic.Parity.Projection.contribution π a b t
```

51 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.cover_unique"></a>

### [`Cubic.Parity.Projection.cover_unique`](../TensorFrontier/PlainCover.lean#L64)

```lean
∀ (D k : ℕ),
  TensorFrontier.Cubic.Hardness.DisjointAnswers (TensorFrontier.Cubic.Parity.Projection.cover D k)
```

60 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.inversion"></a>

### [`Cubic.Parity.Projection.inversion`](../TensorFrontier/WalshTable.lean#L17)

```lean
∀ {X : Type} [inst : Fintype X] (a : TensorFrontier.Cubic.Parity.Projection.Table X)
  (x : TensorFrontier.Cubic.Parity.Projection.Cube X),
  ∑ s,
      TensorFrontier.Cubic.Parity.Projection.coeff a s *
        TensorFrontier.Cubic.Parity.Projection.walsh s x =
    TensorFrontier.Cubic.Parity.Projection.spin (a x)
```

17 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.numerical"></a>

### [`Cubic.Parity.Projection.numerical`](../TensorFrontier/ProjectionGap.lean#L71)

```lean
TensorFrontier.Cubic.Parity.Projection.LabelCoverInput →
  ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
    TensorFrontier.Cubic.Hardness.DisjointAnswers
        (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
      TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
        ∀ g > 0,
          TensorFrontier.Cubic.Hardness.DisjointAnswers
              (TensorFrontier.Cubic.Hardness.GirthProblem F m g) ∧
            TensorFrontier.Cubic.Hardness.NPHard
              (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

1389 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.projection.padding"></a>

### [`Cubic.Parity.Projection.padding`](../TensorFrontier/CoverAccuracy.lean#L18)

```lean
TensorFrontier.Cubic.Parity.Projection.BoundedCover →
  TensorFrontier.Cubic.Parity.Projection.LabelCoverInput
```

264 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.parity"></a>

### [`Cubic.Parity.Projection.parity`](../TensorFrontier/ProjectionGap.lean#L60)

```lean
TensorFrontier.Cubic.Parity.Projection.LabelCoverInput →
  TensorFrontier.Cubic.Parity.Bounded.HastadInput
```

328 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.parseval"></a>

### [`Cubic.Parity.Projection.parseval`](../TensorFrontier/WalshTable.lean#L27)

```lean
∀ {X : Type} [inst : Fintype X] (a : TensorFrontier.Cubic.Parity.Projection.Table X),
  ∑ s, TensorFrontier.Cubic.Parity.Projection.coeff a s ^ 2 = 1
```

22 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.precompute"></a>

### [`Cubic.Parity.Projection.precompute`](../TensorFrontier/PlainCover.lean#L50)

```lean
∀ {X Y : Type} [Fintype X] [Fintype Y] (D : ℕ)
  [inst :
    Finite
      (TensorFrontier.Cubic.Hardness.Tabulate.Raw
        (TensorFrontier.Cubic.Parity.Projection.View D X Y))]
  {a b c : ℕ} [inst_1 : Finite (TensorFrontier.Cubic.Parity.Projection.GameLetter D X Y a b c)],
  TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Parity.Projection.rawProblem D X Y) →
    0 < a →
      0 < b →
        0 < c →
          ∀ {u : ℚ},
            0 < u →
              TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Parity.Projection.expandedProblem D X Y a b c u)
```

254 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.pure_labels"></a>

### [`Cubic.Parity.Projection.pure_labels`](../TensorFrontier/ChooseLabels.lean#L41)

```lean
∀ {X Y E V : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype E] [Fintype V]
  [Nonempty X] [Nonempty Y] {U : Type} [Fintype U] (x : E → U) (y : E → V) (π : E → X → Y)
  (b : U → TensorFrontier.Cubic.Parity.Projection.Weight X)
  (a : V → TensorFrontier.Cubic.Parity.Projection.Weight Y),
  ∃ f g,
    ∑ e, TensorFrontier.Cubic.Parity.Projection.matchValue (π e) (b (x e)) (a (y e)) ≤
      ∑ e, TensorFrontier.Cubic.Parity.Projection.win (π e) (f (x e)) (g (y e))
```

9 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.query_bound"></a>

### [`Cubic.Parity.Projection.query_bound`](../TensorFrontier/QuerySound.lean#L29)

```lean
∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Nonempty Y] (π : X → Y)
  (a : TensorFrontier.Cubic.Parity.Projection.Table Y)
  (b : TensorFrontier.Cubic.Parity.Projection.Table X),
  2 * TensorFrontier.Cubic.Parity.Projection.rate π a b ≤
    1 +
      500 *
        TensorFrontier.Cubic.Parity.Projection.matchValue π
          (TensorFrontier.Cubic.Parity.Projection.mixture b
            TensorFrontier.Cubic.Parity.Projection.spread)
          (TensorFrontier.Cubic.Parity.Projection.decoded a)
```

98 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.query_complete"></a>

### [`Cubic.Parity.Projection.query_complete`](../TensorFrontier/TruthTable.lean#L28)

```lean
∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (π : X → Y) (j : X),
  TensorFrontier.Cubic.Parity.Projection.rate π
      (TensorFrontier.Cubic.Parity.Projection.coordinate (π j))
      (TensorFrontier.Cubic.Parity.Projection.coordinate j) =
    999 / 1000
```

42 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.projection.reduce"></a>

### [`Cubic.Parity.Projection.reduce`](../TensorFrontier/ProjectionGap.lean#L45)

```lean
∀ {D k r ℓ : ℕ} {c : ℚ}
  (w :
    List
      (TensorFrontier.Cubic.Parity.Projection.Data D k
        (TensorFrontier.Cubic.Parity.Projection.amount
          (TensorFrontier.Cubic.Parity.Projection.Labels k)
          (TensorFrontier.Cubic.Parity.Projection.Labels k))
        4 (TensorFrontier.Cubic.Parity.Projection.block r ℓ)))
  (h : Bool),
  TensorFrontier.Cubic.Parity.Projection.question D k
      (TensorFrontier.Cubic.Parity.Projection.amount
        (TensorFrontier.Cubic.Parity.Projection.Labels k)
        (TensorFrontier.Cubic.Parity.Projection.Labels k))
      4 (TensorFrontier.Cubic.Parity.Projection.block r ℓ)
      (c *
        (4 * ↑r *
          ↑(TensorFrontier.Cubic.Parity.Projection.amount
              (TensorFrontier.Cubic.Parity.Projection.Labels k)
              (TensorFrontier.Cubic.Parity.Projection.Labels k))))
      w h →
    TensorFrontier.Cubic.Parity.Bounded.question
      (TensorFrontier.Cubic.Parity.Projection.bound D
        (TensorFrontier.Cubic.Parity.Projection.Labels k)
        (TensorFrontier.Cubic.Parity.Projection.Labels k))
      r ℓ c (List.map TensorFrontier.Cubic.Parity.Projection.translateInput w) h
```

293 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.wheel.rounding"></a>

### [`Cubic.Parity.Wheel.rounding`](../TensorFrontier/WheelCut.lean#L76)

```lean
∀ {r ℓ : ℕ} (W : TensorFrontier.Cubic.Parity.Wheel r ℓ)
  (c : TensorFrontier.Cubic.Parity.WheelPoint r ℓ → Bool),
  ∃ a,
    W.frame.score c +
        ∑ p, TensorFrontier.Cubic.bit (c (Sum.inl p)) (TensorFrontier.Cubic.Parity.send a p.2) ≤
      TensorFrontier.Cubic.Parity.wheelCost ℓ * ↑r
```

33 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.cubic"></a>

### [`Cubic.Parity.cubic`](../TensorFrontier/DeterministicParity.lean#L51)

```lean
TensorFrontier.Cubic.Parity.ParityHardness 6 (139002 / 1000) →
  TensorFrontier.Cubic.Parity.WheelExistence 6 →
    TensorFrontier.Cubic.Hardness.NPHard TensorFrontier.Cubic.Hardness.Source
```

299 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.deterministic"></a>

### [`Cubic.Parity.deterministic`](../TensorFrontier/DeterministicParity.lean#L57)

```lean
TensorFrontier.Cubic.Parity.ParityHardness 6 (139002 / 1000) →
  TensorFrontier.Cubic.Parity.WheelExistence 6 →
    ∀ (F : Type u_1) [inst : Field F] (m : TensorFrontier.Cubic.Hardness.Measure),
      TensorFrontier.Cubic.Hardness.DisjointAnswers
          (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
        TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Hardness.TriangleProblem F m) ∧
          ∀ g > 0,
            TensorFrontier.Cubic.Hardness.DisjointAnswers
                (TensorFrontier.Cubic.Hardness.GirthProblem F m g) ∧
              TensorFrontier.Cubic.Hardness.NPHard
                (TensorFrontier.Cubic.Hardness.GirthProblem F m g)
```

935 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E013](DEPENDENCIES.md#e013) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-cubic.parity.direct"></a>

### [`Cubic.Parity.direct`](../TensorFrontier/DeterministicParity.lean#L31)

```lean
∀ {r : ℕ},
  0 < r →
    ∀ (W : TensorFrontier.Cubic.Parity.Wheel r 6)
      (w : List (TensorFrontier.Cubic.Parity.Letter r 6)) (b : Bool),
      TensorFrontier.Cubic.Parity.Regular r 6 (139002 / 1000) w b →
        TensorFrontier.Cubic.Hardness.Source
          (List.map (TensorFrontier.Cubic.Parity.translate W) w) b
```

269 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.large_hard"></a>

### [`Cubic.Parity.large_hard`](../TensorFrontier/LargeParity.lean#L19)

```lean
TensorFrontier.Cubic.Parity.Bounded.HastadInput →
  ∀ (c : ℚ),
    0 < c →
      ∀ (N : ℕ), TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Parity.Large c N)
```

519 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.long_compare"></a>

### [`Cubic.Parity.long_compare`](../TensorFrontier/ParityThreshold.lean#L72)

```lean
∀ {a m t : ℝ} (b : Bool),
  0 < t →
    TensorFrontier.Cubic.Parity.SmallGap m t b →
      |a - m| ≤ 1 / 1000 * m →
        (1001 * (↑TensorFrontier.Cubic.Parity.longCut * t) < 1000 * a ↔ b = true)
```

7 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.short_compare"></a>

### [`Cubic.Parity.short_compare`](../TensorFrontier/ParityThreshold.lean#L58)

```lean
∀ {n : ℕ} {m a t : ℝ} (b : Bool),
  0 < t →
    ↑n = 144 * t →
      TensorFrontier.Cubic.Parity.SmallGap m t b →
        |a - (30 * ↑n + m)| ≤ 1 / 10000 * (30 * ↑n + m) →
          (TensorFrontier.Cubic.Network.decideHigh n a
              (↑TensorFrontier.Cubic.Parity.shortCut * t) ↔
            b = true)
```

14 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.sized_hard"></a>

### [`Cubic.Parity.sized_hard`](../TensorFrontier/ParityThreshold.lean#L47)

```lean
TensorFrontier.Cubic.Parity.Bounded.HastadInput →
  ∀ (c : ℚ), 0 < c → TensorFrontier.Cubic.Hardness.NPHard (TensorFrontier.Cubic.Parity.Sized c)
```

513 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.strengthen"></a>

### [`Cubic.Parity.strengthen`](../TensorFrontier/JointTolerance.lean#L45)

```lean
∀ (B : Type) [inst : Fintype B] (F : Type u_1) [inst_1 : Field F]
  (m : TensorFrontier.Cubic.Hardness.Measure) (adm : TensorFrontier.Cubic.Hardness.Class B)
  (cmp : TensorFrontier.Cubic.Hardness.Comparison) (ε : ℝ) (δ : ℕ → ℝ) [Nonempty B] {n N : ℕ}
  {p : TensorFrontier.Cubic.Hardness.Parameter} {b : Bool}
  (K : TensorFrontier.Cubic.Network (Fin n × B)),
  0 < ε →
    N ≤ n →
      (∀ (t : ℕ), N ≤ t → δ t ≤ ε * ↑t) →
        m.price K F (TensorFrontier.Cubic.Hardness.enumeration (Fin n × B)) = K.maxCut →
          TensorFrontier.Cubic.Hardness.Target B F m adm cmp ε
              (TensorFrontier.Cubic.Hardness.encode p (TensorFrontier.Cubic.Hardness.block K)) b →
            TensorFrontier.Cubic.Parity.Joint B F m adm cmp ε δ
              (TensorFrontier.Cubic.Hardness.encode p (TensorFrontier.Cubic.Hardness.block K)) b
```

113 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.test_maximum"></a>

### [`Cubic.Parity.test_maximum`](../TensorFrontier/ParityGate.lean#L63)

```lean
∀ (x : TensorFrontier.Cubic.Parity.Bits),
  (∀ (u : TensorFrontier.Cubic.Parity.Inlet ⊕ TensorFrontier.Cubic.Parity.Cross → Bool),
      TensorFrontier.Cubic.Parity.gate.score u + TensorFrontier.Cubic.Parity.wire u x ≤
        58 + 2 * TensorFrontier.Cubic.flag (TensorFrontier.Cubic.Parity.odd x)) ∧
    ∃ u,
      TensorFrontier.Cubic.Parity.gate.score u + TensorFrontier.Cubic.Parity.wire u x =
        58 + 2 * TensorFrontier.Cubic.flag (TensorFrontier.Cubic.Parity.odd x)
```

112 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.parity.twelve"></a>

### [`Cubic.Parity.twelve`](../TensorFrontier/WheelCut.lean#L35)

```lean
TensorFrontier.Cubic.Parity.WheelExistence 12
```

147 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.subcubic.cut_formula"></a>

### [`Cubic.Subcubic.cut_formula`](../TensorFrontier/DoubleCut.lean#L29)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Subcubic V) [inst : Fintype V] (c : V × Bool → Bool),
  G.double.value c =
    G.value (TensorFrontier.Cubic.Subcubic.layer c true) +
        G.value (TensorFrontier.Cubic.Subcubic.layer c false) +
      ∑ v, ∑ i, G.bonus c v i
```

27 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.subcubic.regularization"></a>

### [`Cubic.Subcubic.regularization`](../TensorFrontier/DoubleCut.lean#L65)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Subcubic V) [inst : Fintype V],
  G.double.maxCut = 2 * G.maxCut + (3 * ↑(Fintype.card V) - ↑G.total)
```

42 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.subcubic.total_lower"></a>

### [`Cubic.Subcubic.total_lower`](../TensorFrontier/Subcubic.lean#L53)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Subcubic V) [inst : Fintype V], Fintype.card V ≤ G.total
```

9 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.subcubic.total_upper"></a>

### [`Cubic.Subcubic.total_upper`](../TensorFrontier/Subcubic.lean#L60)

```lean
∀ {V : Type} (G : TensorFrontier.Cubic.Subcubic V) [inst : Fintype V],
  G.total ≤ 3 * Fintype.card V
```

8 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.twosides.bound"></a>

### [`Cubic.TwoSides.bound`](../TensorFrontier/DiagonalMinor.lean#L72)

```lean
∀ {V J : Type} [inst : Fintype V] [inst_1 : Fintype J] {Y : V → Type} {K : Type u_2}
  [inst_2 : Field K] {r : ℕ} {f : J → J → (i : V) → Y i} [DecidableEq J],
  TensorFrontier.Cubic.TwoSides f →
    ∀ {T : TensorFrontier.ArrayTensor K Y},
      TensorFrontier.Cubic.Border T r → (∀ (x y : J), T (f x y) ≠ 0 ↔ x = y) → Fintype.card J ≤ r
```

12 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.valid.four"></a>

### [`Cubic.Valid.four`](../TensorFrontier/FourMass.lean#L44)

```lean
∀ {V : Type} [inst : Fintype V] {d : V → V → ℝ},
  TensorFrontier.Cubic.Valid d →
    ∀ (a b c e : V), d a b + d a c + d a e + d b c + d b e + d c e ≤ 4
```

8 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.valid.half_budget"></a>

### [`Cubic.Valid.half_budget`](../TensorFrontier/TerminalCost.lean#L94)

```lean
∀ {V : Type} [inst : Fintype V] {d : V → V → ℝ} {P Q : V},
  TensorFrontier.Cubic.Valid d →
    TensorFrontier.Cubic.Diameter d P Q →
      ∀ (t r X : TensorFrontier.Cubic.Tri V) (a b c : V),
        TensorFrontier.Cubic.Valid.length d t r X a b c + TensorFrontier.Cubic.error d P Q t / 2 ≤
          15
```

38 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.valid.rounding"></a>

### [`Cubic.Valid.rounding`](../TensorFrontier/DiameterRound.lean#L55)

```lean
∀ {V : Type} [inst : Fintype V] {d : V → V → ℝ} {P Q : V},
  TensorFrontier.Cubic.Valid d →
    TensorFrontier.Cubic.Diameter d P Q →
      ∀ (u v : V),
        d u (TensorFrontier.Cubic.target P Q (TensorFrontier.Cubic.near d P Q u)) ≤
          4 * TensorFrontier.Cubic.Valid.defect d u v
```

18 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.crossing_rank"></a>

### [`Cubic.crossing_rank`](../TensorFrontier/CrossingRank.lean#L45)

```lean
∀ {V : Type} [inst : Fintype V] {E : V → V → Prop} {F : Type u_1} {K : Type u_2}
  [inst_1 : Field F] [inst_2 : Field K] {s r : ℕ} (sym : ∀ (i j : V), E i j → E j i)
  (c : V → Bool) {T : TensorFrontier.ArrayTensor K fun v => Fin s → TensorFrontier.Leg E 2 v},
  (∀ (x : (i : V) → (fun v => Fin s → TensorFrontier.Leg E 2 v) i),
      T x ≠ 0 ↔ (TensorFrontier.graphTensor F E sym 2).power s x ≠ 0) →
    TensorFrontier.Cubic.Border T r → 2 ^ (s * TensorFrontier.Cubic.crossings E c) ≤ r
```

55 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.gap_constants"></a>

### [`Cubic.gap_constants`](../TensorFrontier/CubicGap.lean#L46)

```lean
0 < 1 / 10000 ∧ 1 / 10000 < 1 / 302 ∧ 10031 / 9969 < TensorFrontier.Cubic.ratio
```

5 local declarations including the result. No tracked external theorem.

<a id="theorem-cubic.local_reduction"></a>

### [`Cubic.local_reduction`](../TensorFrontier/CubicGap.lean#L35)

```lean
∀ {V : Type} (A : TensorFrontier.Cubic.Port V → TensorFrontier.Cubic.Port V)
  (p : TensorFrontier.Cubic.Port (V × TensorFrontier.Cubic.Node)),
  TensorFrontier.Cubic.rewire A p = TensorFrontier.Cubic.answer A (TensorFrontier.Cubic.query p)
```

26 local declarations including the result. No tracked external theorem.

<a id="section-expanders"></a>

## Expanders

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Expanders.Curve.family`](#theorem-expanders.curve.family) | theorem | Mathlib only | [ExpanderGraph.lean#L93](../TensorFrontier/ExpanderGraph.lean#L93) |
| [`Expanders.Curve.fibers`](#theorem-expanders.curve.fibers) | theorem | Mathlib only | [CubicFibers.lean#L85](../TensorFrontier/CubicFibers.lean#L85) |
| [`Expanders.Curve.walk`](#theorem-expanders.curve.walk) | theorem | Mathlib only | [ThreeSteps.lean#L51](../TensorFrontier/ThreeSteps.lean#L51) |
| [`Expanders.bounds`](#theorem-expanders.bounds) | theorem | Mathlib only | [ExpanderAnswers.lean#L25](../TensorFrontier/ExpanderAnswers.lean#L25) |
| [`Expanders.clique_quadratic`](#theorem-expanders.clique_quadratic) | theorem | Mathlib only | [TriangleMass.lean#L33](../TensorFrontier/TriangleMass.lean#L33) |
| [`Expanders.cone_lower`](#theorem-expanders.cone_lower) | theorem | Mathlib only | [TriangleMass.lean#L104](../TensorFrontier/TriangleMass.lean#L104) |
| [`Expanders.counterexample`](#theorem-expanders.counterexample) | theorem | Mathlib only | [ExpanderAnswers.lean#L46](../TensorFrontier/ExpanderAnswers.lean#L46) |
| [`Expanders.expansion.sdp_bound`](#theorem-expanders.expansion.sdp_bound) | theorem | Mathlib only | [ExpanderSDP.lean#L68](../TensorFrontier/ExpanderSDP.lean#L68) |
| [`Expanders.gap`](#theorem-expanders.gap) | theorem | Mathlib only | [ExpanderAnswers.lean#L39](../TensorFrontier/ExpanderAnswers.lean#L39) |
| [`Expanders.no_constant`](#theorem-expanders.no_constant) | theorem | Mathlib only | [ExpanderAnswers.lean#L59](../TensorFrontier/ExpanderAnswers.lean#L59) |
| [`Expanders.walkIdentity.connected`](#theorem-expanders.walkidentity.connected) | theorem | Mathlib only | [ExpanderGraph.lean#L28](../TensorFrontier/ExpanderGraph.lean#L28) |
| [`Expanders.walkIdentity.expand`](#theorem-expanders.walkidentity.expand) | theorem | Mathlib only | [WalkPolynomial.lean#L71](../TensorFrontier/WalkPolynomial.lean#L71) |

<a id="theorem-expanders.curve.family"></a>

### [`Expanders.Curve.family`](../TensorFrontier/ExpanderGraph.lean#L93)

```lean
∀ (j : ℕ),
  4 ≤ j →
    (TensorFrontier.Expanders.Curve.exampleGraph j).Connected ∧
      TensorFrontier.Expanders.triangleFree (TensorFrontier.Expanders.Curve.exampleGraph j) ∧
        TensorFrontier.Expanders.regular (TensorFrontier.Expanders.Curve.exampleGraph j)
            (TensorFrontier.Expanders.Curve.deg j) ∧
          TensorFrontier.Expanders.expansion (TensorFrontier.Expanders.Curve.exampleGraph j)
              (TensorFrontier.Expanders.Curve.sigma j) ∧
            ↑(Fintype.card (TensorFrontier.Expanders.Curve.vertex j)) =
              TensorFrontier.Expanders.Curve.size j ^ 2
```

73 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.curve.fibers"></a>

### [`Expanders.Curve.fibers`](../TensorFrontier/CubicFibers.lean#L85)

```lean
∀ {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Fintype K],
  (Function.Bijective fun u => u ^ 3) →
    ∀ (g : K → ℝ),
      ∑ u, ∑ v, g (u * v * (u + v)) =
        2 * ↑(Fintype.card K) * g 0 + (↑(Fintype.card K) - 2) * ∑ z, g z
```

8 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.curve.walk"></a>

### [`Expanders.Curve.walk`](../TensorFrontier/ThreeSteps.lean#L51)

```lean
∀ {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Fintype K],
  (Function.Bijective fun u => u ^ 3) →
    ∀ {c : ℝ},
      c ^ 2 = 2 * ↑(Fintype.card K) →
        TensorFrontier.Expanders.walkIdentity (TensorFrontier.Expanders.Curve.graph K) c
          (↑(Fintype.card K) - 2)
```

27 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.bounds"></a>

### [`Expanders.bounds`](../TensorFrontier/ExpanderAnswers.lean#L25)

```lean
∀ {j : ℕ},
  4 ≤ j →
    0 < TensorFrontier.Expanders.edges (TensorFrontier.Expanders.Curve.exampleGraph j) ∧
      TensorFrontier.Expanders.sdp (TensorFrontier.Expanders.Curve.exampleGraph j) ≤
          8 / 15 *
            TensorFrontier.Expanders.edges (TensorFrontier.Expanders.Curve.exampleGraph j) ∧
        (8 / 15 + 1 / 500) *
            TensorFrontier.Expanders.edges (TensorFrontier.Expanders.Curve.exampleGraph j) <
          TensorFrontier.Expanders.kappa (TensorFrontier.Expanders.Curve.exampleGraph j)
```

310 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.clique_quadratic"></a>

### [`Expanders.clique_quadratic`](../TensorFrontier/TriangleMass.lean#L33)

```lean
∀ {V : Type} [inst : Fintype V] {G : SimpleGraph V},
  TensorFrontier.Expanders.triangleFree G →
    ∀ {p : V → ℝ},
      p ∈ TensorFrontier.Expanders.simplex V →
        ∑ i, p i * TensorFrontier.Expanders.applyA G p i ≤ 1 / 2
```

7 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.cone_lower"></a>

### [`Expanders.cone_lower`](../TensorFrontier/TriangleMass.lean#L104)

```lean
∀ {V : Type} [inst : Fintype V] {G : SimpleGraph V} [Nonempty V],
  TensorFrontier.Expanders.triangleFree G →
    2 / (2 + √3) * TensorFrontier.Expanders.edges G ≤ TensorFrontier.Expanders.kappa G
```

219 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.counterexample"></a>

### [`Expanders.counterexample`](../TensorFrontier/ExpanderAnswers.lean#L46)

```lean
(TensorFrontier.Expanders.Curve.exampleGraph 4).Connected ∧
  TensorFrontier.Expanders.triangleFree (TensorFrontier.Expanders.Curve.exampleGraph 4) ∧
    TensorFrontier.Expanders.regular (TensorFrontier.Expanders.Curve.exampleGraph 4) 511 ∧
      TensorFrontier.Expanders.expansion (TensorFrontier.Expanders.Curve.exampleGraph 4) 33 ∧
        Fintype.card (TensorFrontier.Expanders.Curve.vertex 4) = 262144 ∧
          TensorFrontier.Expanders.sdp (TensorFrontier.Expanders.Curve.exampleGraph 4) <
            TensorFrontier.Expanders.kappa (TensorFrontier.Expanders.Curve.exampleGraph 4)
```

312 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.expansion.sdp_bound"></a>

### [`Expanders.expansion.sdp_bound`](../TensorFrontier/ExpanderSDP.lean#L68)

```lean
∀ {V : Type} [inst : Fintype V] {G : SimpleGraph V} [Nonempty V] {s r : ℝ},
  TensorFrontier.Expanders.expansion G s →
    TensorFrontier.Expanders.regular G r →
      0 < r →
        0 ≤ s →
          TensorFrontier.Expanders.sdp G ≤
            (1 / 2 + s / (2 * r)) * TensorFrontier.Expanders.edges G
```

27 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.gap"></a>

### [`Expanders.gap`](../TensorFrontier/ExpanderAnswers.lean#L39)

```lean
∀ {j : ℕ},
  4 ≤ j →
    TensorFrontier.Expanders.sdp (TensorFrontier.Expanders.Curve.exampleGraph j) +
        TensorFrontier.Expanders.edges (TensorFrontier.Expanders.Curve.exampleGraph j) / 500 <
      TensorFrontier.Expanders.kappa (TensorFrontier.Expanders.Curve.exampleGraph j)
```

311 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.no_constant"></a>

### [`Expanders.no_constant`](../TensorFrontier/ExpanderAnswers.lean#L59)

```lean
∀ (C R ε : ℝ),
  0 < ε →
    ∃ j,
      4 ≤ j ∧
        R < TensorFrontier.Expanders.Curve.deg j ∧
          0 < TensorFrontier.Expanders.Curve.deg j ∧
            0 < TensorFrontier.Expanders.Curve.sigma j ∧
              TensorFrontier.Expanders.Curve.sigma j / TensorFrontier.Expanders.Curve.deg j < ε ∧
                (TensorFrontier.Expanders.Curve.exampleGraph j).Connected ∧
                  TensorFrontier.Expanders.triangleFree
                      (TensorFrontier.Expanders.Curve.exampleGraph j) ∧
                    TensorFrontier.Expanders.regular
                        (TensorFrontier.Expanders.Curve.exampleGraph j)
                        (TensorFrontier.Expanders.Curve.deg j) ∧
                      TensorFrontier.Expanders.expansion
                          (TensorFrontier.Expanders.Curve.exampleGraph j)
                          (TensorFrontier.Expanders.Curve.sigma j) ∧
                        (∀ (w : ℝ),
                            w ≠ TensorFrontier.Expanders.Curve.deg j →
                              ∀ (f : TensorFrontier.Expanders.Curve.vertex j → ℝ),
                                (∃ i, f i ≠ 0) →
                                  (∀ (i : TensorFrontier.Expanders.Curve.vertex j),
                                      TensorFrontier.Expanders.applyA
                                          (TensorFrontier.Expanders.Curve.exampleGraph j) f i =
                                        w * f i) →
                                    |w| ≤ TensorFrontier.Expanders.Curve.sigma j) ∧
                          TensorFrontier.Expanders.sdp
                                  (TensorFrontier.Expanders.Curve.exampleGraph j) +
                                TensorFrontier.Expanders.edges
                                    (TensorFrontier.Expanders.Curve.exampleGraph j) /
                                  500 <
                              TensorFrontier.Expanders.kappa
                                (TensorFrontier.Expanders.Curve.exampleGraph j) ∧
                            (1 / 2 +
                                  C *
                                    (TensorFrontier.Expanders.Curve.sigma j /
                                      TensorFrontier.Expanders.Curve.deg j)) *
                                TensorFrontier.Expanders.edges
                                  (TensorFrontier.Expanders.Curve.exampleGraph j) <
                              TensorFrontier.Expanders.kappa
                                (TensorFrontier.Expanders.Curve.exampleGraph j)
```

318 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.walkidentity.connected"></a>

### [`Expanders.walkIdentity.connected`](../TensorFrontier/ExpanderGraph.lean#L28)

```lean
∀ {V : Type} [inst : Fintype V] {G : SimpleGraph V} [Nonempty V] {c k : ℝ},
  TensorFrontier.Expanders.walkIdentity G c k → k ≠ 0 → G.Connected
```

7 local declarations including the result. No tracked external theorem.

<a id="theorem-expanders.walkidentity.expand"></a>

### [`Expanders.walkIdentity.expand`](../TensorFrontier/WalkPolynomial.lean#L71)

```lean
∀ {V : Type} [inst : Fintype V] {G : SimpleGraph V} {c k : ℝ},
  TensorFrontier.Expanders.walkIdentity G c k →
    0 < c → TensorFrontier.Expanders.expansion G (1 + c)
```

16 local declarations including the result. No tracked external theorem.

<a id="section-format"></a>

## Format

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Format.cheap_star`](#theorem-format.cheap_star) | theorem | Core | [CheapStar.lean#L33](../TensorFrontier/CheapStar.lean#L33) |
| [`Format.extension`](#theorem-format.extension) | theorem | Core | [CostExtension.lean#L55](../TensorFrontier/CostExtension.lean#L55) |
| [`Format.median_lower`](#theorem-format.median_lower) | theorem | Core | [MedianLower.lean#L60](../TensorFrontier/MedianLower.lean#L60) |
| [`Format.triangle_lower`](#theorem-format.triangle_lower) | theorem | Core | [OddPlane.lean#L42](../TensorFrontier/OddPlane.lean#L42) |

<a id="theorem-format.cheap_star"></a>

### [`Format.cheap_star`](../TensorFrontier/CheapStar.lean#L33)

```lean
∀ {n : ℕ} {F : Type u_1} [inst : Field F] [NeZero n] [Nontrivial (Fin n)] {X : Type}
  [inst_3 : MetricSpace X] (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices F X)
  (p : TensorFrontier.Format.Old n → X),
  (∃ i j, 0 < dist (p i) (p j)) →
    ∃ Y x q z,
      OAI.HyperbolicObstruction.CATZero Y ∧
        (∀ (i j : TensorFrontier.Format.Old n), dist (q i) (q j) = dist (p i) (p j)) ∧
          ∑ i, dist z (q (some i)) ≤
            P.price
                (OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.diagonal
                  (TensorFrontier.Format.Old n) F (Fin 2))
                p *
              TensorFrontier.sigma F n
```

150 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E132](DEPENDENCIES.md#e132) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E143](DEPENDENCIES.md#e143) [E144](DEPENDENCIES.md#e144) [E145](DEPENDENCIES.md#e145) [E146](DEPENDENCIES.md#e146) [E148](DEPENDENCIES.md#e148) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E153](DEPENDENCIES.md#e153) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E156](DEPENDENCIES.md#e156) [E157](DEPENDENCIES.md#e157) [E158](DEPENDENCIES.md#e158) [E159](DEPENDENCIES.md#e159) [E160](DEPENDENCIES.md#e160) [E161](DEPENDENCIES.md#e161) [E162](DEPENDENCIES.md#e162) [E163](DEPENDENCIES.md#e163) [E164](DEPENDENCIES.md#e164) [E165](DEPENDENCIES.md#e165) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E170](DEPENDENCIES.md#e170) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E178](DEPENDENCIES.md#e178) [E182](DEPENDENCIES.md#e182) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E185](DEPENDENCIES.md#e185) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E188](DEPENDENCIES.md#e188) [E189](DEPENDENCIES.md#e189) [E190](DEPENDENCIES.md#e190) [E195](DEPENDENCIES.md#e195) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E204](DEPENDENCIES.md#e204) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E207](DEPENDENCIES.md#e207) [E208](DEPENDENCIES.md#e208) [E210](DEPENDENCIES.md#e210) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216) [E217](DEPENDENCIES.md#e217)

<a id="theorem-format.extension"></a>

### [`Format.extension`](../TensorFrontier/CostExtension.lean#L55)

```lean
∀ {F : Type u_1} [inst : Field F] {I : Type} [inst_1 : Fintype I] [inst_2 : Nonempty I]
  (φ : ↑(TensorFrontier.GraphPrice.Point F I))
  (A : OAI.LinearAlgebra.SpectralBooks.SiteTensor.NonzeroProduct (Option I) F) (L : ℝ),
  0 ≤ L →
    (∀ (s : ℕ),
        OAI.LinearAlgebra.SpectralBooks.SiteTensor.classContractionPrice φ
            (OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct (s • A)) ≤
          ↑s * L) →
      ∃ ψ,
        (∀ (X : OAI.LinearAlgebra.SpectralBooks.SiteTensor.NonzeroProduct I F),
            (OAI.LinearAlgebra.SpectralBooks.SiteTensor.logPoint ψ)
                (OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldProduct X) =
              (OAI.LinearAlgebra.SpectralBooks.SiteTensor.logPoint φ) X) ∧
          (OAI.LinearAlgebra.SpectralBooks.SiteTensor.logPoint ψ) A ≤ L
```

4 local declarations including the result. External theorems [E143](DEPENDENCIES.md#e143) [E144](DEPENDENCIES.md#e144) [E145](DEPENDENCIES.md#e145) [E146](DEPENDENCIES.md#e146) [E148](DEPENDENCIES.md#e148) [E156](DEPENDENCIES.md#e156) [E157](DEPENDENCIES.md#e157) [E158](DEPENDENCIES.md#e158) [E159](DEPENDENCIES.md#e159) [E160](DEPENDENCIES.md#e160) [E161](DEPENDENCIES.md#e161) [E183](DEPENDENCIES.md#e183) [E185](DEPENDENCIES.md#e185) [E188](DEPENDENCIES.md#e188) [E217](DEPENDENCIES.md#e217)

<a id="theorem-format.median_lower"></a>

### [`Format.median_lower`](../TensorFrontier/MedianLower.lean#L60)

```lean
∀ {X : Type u_1} [inst : MetricSpace X] {D h K M α : ℝ},
  OAI.HyperbolicObstruction.CATZero X →
    ∀ (A B C O z : X),
      dist A B = D →
        dist A O = D / 2 →
          dist O B = D / 2 →
            dist C A = K →
              dist C B = K →
                dist C O = h →
                  K ^ 2 = h ^ 2 + D ^ 2 / 4 →
                    0 < D →
                      0 < M →
                        α ^ 2 + 1 / 4 = M ^ 2 → α * D + h ≤ M * dist z A + M * dist z B + dist z C
```

4 local declarations including the result. External theorems [E099](DEPENDENCIES.md#e099) [E100](DEPENDENCIES.md#e100) [E102](DEPENDENCIES.md#e102) [E109](DEPENDENCIES.md#e109) [E110](DEPENDENCIES.md#e110)

<a id="theorem-format.triangle_lower"></a>

### [`Format.triangle_lower`](../TensorFrontier/OddPlane.lean#L42)

```lean
∀ {m : ℕ} {F : Type u_1} [inst : Field F],
  OAI.Hierarchy.HasSpectralFlat F 2 → 1 ≤ m → TensorFrontier.Wire.TriangleLower F m
```

175 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E099](DEPENDENCIES.md#e099) [E100](DEPENDENCIES.md#e100) [E101](DEPENDENCIES.md#e101) [E102](DEPENDENCIES.md#e102) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E109](DEPENDENCIES.md#e109) [E110](DEPENDENCIES.md#e110) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E132](DEPENDENCIES.md#e132) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E143](DEPENDENCIES.md#e143) [E144](DEPENDENCIES.md#e144) [E145](DEPENDENCIES.md#e145) [E146](DEPENDENCIES.md#e146) [E148](DEPENDENCIES.md#e148) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E153](DEPENDENCIES.md#e153) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E156](DEPENDENCIES.md#e156) [E157](DEPENDENCIES.md#e157) [E158](DEPENDENCIES.md#e158) [E159](DEPENDENCIES.md#e159) [E160](DEPENDENCIES.md#e160) [E161](DEPENDENCIES.md#e161) [E162](DEPENDENCIES.md#e162) [E163](DEPENDENCIES.md#e163) [E164](DEPENDENCIES.md#e164) [E165](DEPENDENCIES.md#e165) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E170](DEPENDENCIES.md#e170) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E178](DEPENDENCIES.md#e178) [E182](DEPENDENCIES.md#e182) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E185](DEPENDENCIES.md#e185) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E188](DEPENDENCIES.md#e188) [E189](DEPENDENCIES.md#e189) [E190](DEPENDENCIES.md#e190) [E191](DEPENDENCIES.md#e191) [E194](DEPENDENCIES.md#e194) [E195](DEPENDENCIES.md#e195) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E204](DEPENDENCIES.md#e204) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E207](DEPENDENCIES.md#e207) [E208](DEPENDENCIES.md#e208) [E210](DEPENDENCIES.md#e210) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216) [E217](DEPENDENCIES.md#e217)

<a id="section-graphprice"></a>

## GraphPrice

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`GraphPrice.actual_mass`](#theorem-graphprice.actual_mass) | theorem | Core | [ActualMass.lean#L81](../TensorFrontier/ActualMass.lean#L81) |
| [`GraphPrice.actual_tests`](#theorem-graphprice.actual_tests) | theorem | Core | [ActualTests.lean#L54](../TensorFrontier/ActualTests.lean#L54) |
| [`GraphPrice.clique_bound`](#theorem-graphprice.clique_bound) | theorem | Core | [Complete.lean#L80](../TensorFrontier/Complete.lean#L80) |
| [`GraphPrice.exponent_star`](#theorem-graphprice.exponent_star) | theorem | Core | [OddUpper.lean#L40](../TensorFrontier/OddUpper.lean#L40) |
| [`GraphPrice.graph_max`](#theorem-graphprice.graph_max) | theorem | Core | [WireScore.lean#L62](../TensorFrontier/WireScore.lean#L62) |

<a id="theorem-graphprice.actual_mass"></a>

### [`GraphPrice.actual_mass`](../TensorFrontier/ActualMass.lean#L81)

```lean
∀ {F : Type u_1} [inst : Field F] {m : ℕ} [inst_1 : NeZero m]
  (φ : ↑(TensorFrontier.GraphPrice.Point F (Fin m))) (w : Fin m → ℝ),
  (∀ (i : Fin m), 0 ≤ w i) →
    2 * ∑ i, ∑ j, w i * w j * OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance φ 1 i j ≤
      (∑ i, w i) ^ 2
```

57 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E141](DEPENDENCIES.md#e141) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187)

<a id="theorem-graphprice.actual_tests"></a>

### [`GraphPrice.actual_tests`](../TensorFrontier/ActualTests.lean#L54)

```lean
∀ {n : ℕ} {F : Type u_1} [inst : Field F] [inst_1 : NeZero n] {X : Type} [inst_2 : MetricSpace X]
  (φ : ↑(TensorFrontier.GraphPrice.Point F (Fin n)))
  (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices F X) (p : Fin n → X),
  OAI.HyperbolicObstruction.CATZero X →
    (∀ (i j : Fin n),
        dist (p i) (p j) = OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance φ 1 i j) →
      (∀ (q : Fin 3 → Fin n),
          P.price (TensorFrontier.Sector.bit F) (p ∘ q) =
            OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawLogPrice φ 1
              ((TensorFrontier.Sector.bit F).group q)) →
        TensorFrontier.Wire.Tests p
```

102 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E141](DEPENDENCIES.md#e141) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E190](DEPENDENCIES.md#e190) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E205](DEPENDENCIES.md#e205) [E210](DEPENDENCIES.md#e210) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216)

<a id="theorem-graphprice.clique_bound"></a>

### [`GraphPrice.clique_bound`](../TensorFrontier/Complete.lean#L80)

```lean
∀ (F : Type u_1) [inst : Field F] (n : ℕ) [inst_1 : NeZero n],
  2 ≤ n →
    Real.logb 2
        (OAI.LinearAlgebra.SpectralBooks.SiteTensor.asymptoticRank
          (TensorFrontier.GraphPrice.clique F n 2)) ≤
      ↑n ^ 2 / 4
```

39 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E141](DEPENDENCIES.md#e141) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174)

<a id="theorem-graphprice.exponent_star"></a>

### [`GraphPrice.exponent_star`](../TensorFrontier/OddUpper.lean#L40)

```lean
∀ {n d : ℕ} {F : Type u_1} [inst : Field F] [NeZero n] [Nontrivial (Fin n)] {a : Fin n → ℕ}
  (T : TensorFrontier.ArrayTensor F fun i => Fin (a i)),
  2 ≤ d →
    (∀ (i : Fin n), a i ≤ d) →
      (∃ x, T x ≠ 0) →
        ∃ X x p,
          TensorFrontier.CAT0 X ∧
            TensorFrontier.Wire.Tests p ∧ TensorFrontier.Wire.Star p (T.exponent d)
```

123 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E190](DEPENDENCIES.md#e190) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E210](DEPENDENCIES.md#e210) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216)

<a id="theorem-graphprice.graph_max"></a>

### [`GraphPrice.graph_max`](../TensorFrontier/WireScore.lean#L62)

```lean
∀ {n d : ℕ} [inst : NeZero n] [Nontrivial (Fin n)] (F : Type u_2) [inst_2 : Field F]
  (E : Fin n → Fin n → Prop) (sym : ∀ (i j : Fin n), E i j → E j i),
  (∀ (i : Fin n), ¬E i i) →
    2 ≤ d →
      ∃ ψ,
        (TensorFrontier.graphTensor F E sym d).exponent d =
          ∑ i,
            ∑ j with i < j ∧ E i j,
              OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance ψ 1 i j
```

51 local declarations including the result. External theorems [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E151](DEPENDENCIES.md#e151) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E187](DEPENDENCIES.md#e187)

<a id="section-hom"></a>

## Hom

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Hom.Inj.Cover.Pins.width`](#theorem-hom.inj.cover.pins.width) | theorem | Core | [InjectivePresentation.lean#L20](../TensorFrontier/InjectivePresentation.lean#L20) |
| [`Hom.Inj.Cover.branches`](#theorem-hom.inj.cover.branches) | theorem | Mathlib only | [CoverSum.lean#L18](../TensorFrontier/CoverSum.lean#L18) |
| [`Hom.Inj.Cover.pins`](#theorem-hom.inj.cover.pins) | theorem | Mathlib only | [MatchingCover.lean#L25](../TensorFrontier/MatchingCover.lean#L25) |
| [`Hom.Inj.Cover.place_grid`](#theorem-hom.inj.cover.place_grid) | theorem | Mathlib only | [TypeInjection.lean#L45](../TensorFrontier/TypeInjection.lean#L45) |
| [`Hom.Inj.Cover.upper`](#theorem-hom.inj.cover.upper) | theorem | Core | [CoverFormula.lean#L77](../TensorFrontier/CoverFormula.lean#L77) |
| [`Hom.Inj.Cover.width`](#theorem-hom.inj.cover.width) | theorem | Mathlib only | [CoverLogic.lean#L51](../TensorFrontier/CoverLogic.lean#L51) |
| [`Hom.Inj.Family.classification`](#theorem-hom.inj.family.classification) | theorem | Core | [SubgraphClassification.lean#L60](../TensorFrontier/SubgraphClassification.lean#L60) |
| [`Hom.Inj.Family.logic`](#theorem-hom.inj.family.logic) | theorem | Mathlib only | [SubgraphLogic.lean#L28](../TensorFrontier/SubgraphLogic.lean#L28) |
| [`Hom.Inj.Merge.expansion`](#theorem-hom.inj.merge.expansion) | theorem | Mathlib only | [QuotientSum.lean#L47](../TensorFrontier/QuotientSum.lean#L47) |
| [`Hom.Inj.Merge.sieve`](#theorem-hom.inj.merge.sieve) | theorem | Mathlib only | [CollisionQuotient.lean#L82](../TensorFrontier/CollisionQuotient.lean#L82) |
| [`Hom.Inj.Parity.parity_game`](#theorem-hom.inj.parity.parity_game) | theorem | Mathlib only | [ParityGame.lean#L67](../TensorFrontier/ParityGame.lean#L67) |
| [`Hom.Inj.Parity.separates`](#theorem-hom.inj.parity.separates) | theorem | Mathlib only | [ParityObstruction.lean#L41](../TensorFrontier/ParityObstruction.lean#L41) |
| [`Hom.Inj.Parity.twin`](#theorem-hom.inj.parity.twin) | theorem | Mathlib only | [ParityBoards.lean#L46](../TensorFrontier/ParityBoards.lean#L46) |
| [`Hom.Inj.Saturated.Series.Deletions.exact`](#theorem-hom.inj.saturated.series.deletions.exact) | theorem | Core | [DeletionArithmetic.lean#L49](../TensorFrontier/DeletionArithmetic.lean#L49) |
| [`Hom.Inj.Saturated.Series.hard`](#theorem-hom.inj.saturated.series.hard) | theorem | Core | [DeletionArithmetic.lean#L69](../TensorFrontier/DeletionArithmetic.lean#L69) |
| [`Hom.Inj.Saturated.Series.logic`](#theorem-hom.inj.saturated.series.logic) | theorem | Mathlib only | [DeletionLogic.lean#L71](../TensorFrontier/DeletionLogic.lean#L71) |
| [`Hom.Inj.Saturated.clique_projection`](#theorem-hom.inj.saturated.clique_projection) | theorem | Mathlib only | [SaturatedClique.lean#L32](../TensorFrontier/SaturatedClique.lean#L32) |
| [`Hom.Inj.Saturated.counting_forces_deletion`](#theorem-hom.inj.saturated.counting_forces_deletion) | theorem | Mathlib only | [TypeObstruction.lean#L79](../TensorFrontier/TypeObstruction.lean#L79) |
| [`Hom.Inj.Saturated.layout_or_thin`](#theorem-hom.inj.saturated.layout_or_thin) | theorem | Mathlib only | [ReservedSlots.lean#L74](../TensorFrontier/ReservedSlots.lean#L74) |
| [`Hom.Inj.Saturated.lower`](#theorem-hom.inj.saturated.lower) | theorem | Core | [SaturatedLower.lean#L32](../TensorFrontier/SaturatedLower.lean#L32) |
| [`Hom.Inj.Saturated.thin_iff`](#theorem-hom.inj.saturated.thin_iff) | theorem | Mathlib only | [MatrixDeletion.lean#L46](../TensorFrontier/MatrixDeletion.lean#L46) |
| [`Hom.Inj.Saturated.thin_logic`](#theorem-hom.inj.saturated.thin_logic) | theorem | Mathlib only | [DeletionLogic.lean#L37](../TensorFrontier/DeletionLogic.lean#L37) |
| [`Hom.Inj.Saturated.upper`](#theorem-hom.inj.saturated.upper) | theorem | Core | [DeletionFormula.lean#L76](../TensorFrontier/DeletionFormula.lean#L76) |
| [`Hom.Inj.clone_transfer`](#theorem-hom.inj.clone_transfer) | theorem | Mathlib only | [CloneReduction.lean#L85](../TensorFrontier/CloneReduction.lean#L85) |
| [`Hom.Inj.color_select`](#theorem-hom.inj.color_select) | theorem | Mathlib only | [ColorFilter.lean#L90](../TensorFrontier/ColorFilter.lean#L90) |
| [`Hom.Inj.count_lifts`](#theorem-hom.inj.count_lifts) | theorem | Mathlib only | [CloneFibers.lean#L88](../TensorFrontier/CloneFibers.lean#L88) |
| [`Hom.Inj.counting_lower`](#theorem-hom.inj.counting_lower) | theorem | Mathlib only | [MatchingWidth.lean#L42](../TensorFrontier/MatchingWidth.lean#L42) |
| [`Hom.Inj.extract`](#theorem-hom.inj.extract) | theorem | Core | [MatchingCost.lean#L61](../TensorFrontier/MatchingCost.lean#L61) |
| [`Hom.Inj.filter_project`](#theorem-hom.inj.filter_project) | theorem | Mathlib only | [MatchingProjection.lean#L96](../TensorFrontier/MatchingProjection.lean#L96) |
| [`Hom.Inj.logic_of_presentation`](#theorem-hom.inj.logic_of_presentation) | theorem | Core | [InjectivePresentation.lean#L58](../TensorFrontier/InjectivePresentation.lean#L58) |
| [`Hom.Inj.lower`](#theorem-hom.inj.lower) | theorem | Core | [MatchingLower.lean#L38](../TensorFrontier/MatchingLower.lean#L38) |
| [`Hom.Inj.mass_pos`](#theorem-hom.inj.mass_pos) | theorem | Mathlib only | [MatchingWitness.lean#L83](../TensorFrontier/MatchingWitness.lean#L83) |
| [`Hom.Inj.matching_project`](#theorem-hom.inj.matching_project) | theorem | Mathlib only | [MatchingClique.lean#L83](../TensorFrontier/MatchingClique.lean#L83) |
| [`Hom.Inj.pool_leading`](#theorem-hom.inj.pool_leading) | theorem | Mathlib only | [ClonePolynomial.lean#L89](../TensorFrontier/ClonePolynomial.lean#L89) |
| [`Hom.Inj.selectors`](#theorem-hom.inj.selectors) | theorem | Mathlib only | [CloneSamples.lean#L54](../TensorFrontier/CloneSamples.lean#L54) |
| [`Hom.Inj.simple_lower`](#theorem-hom.inj.simple_lower) | theorem | Core | [MatchingLower.lean#L67](../TensorFrontier/MatchingLower.lean#L67) |
| [`Hom.Inj.square_orbits`](#theorem-hom.inj.square_orbits) | theorem | Core | [SubgraphOrbits.lean#L22](../TensorFrontier/SubgraphOrbits.lean#L22) |
| [`Hom.Kit.detects`](#theorem-hom.kit.detects) | theorem | Core | [Detection.lean#L41](../TensorFrontier/Detection.lean#L41) |
| [`Hom.Kit.distinct_live`](#theorem-hom.kit.distinct_live) | theorem | Core | [DistinctRegime.lean#L17](../TensorFrontier/DistinctRegime.lean#L17) |
| [`Hom.Kit.extraction`](#theorem-hom.kit.extraction) | theorem | Core | [Extract.lean#L92](../TensorFrontier/Extract.lean#L92) |
| [`Hom.Kit.narrow_live`](#theorem-hom.kit.narrow_live) | theorem | Core | [NarrowRegime.lean#L45](../TensorFrontier/NarrowRegime.lean#L45) |
| [`Hom.Mesh.of_width`](#theorem-hom.mesh.of_width) | theorem | Core | [Mesh.lean#L55](../TensorFrontier/Mesh.lean#L55) |
| [`Hom.Net.Flow.flag_sum`](#theorem-hom.net.flow.flag_sum) | theorem | Core | [Parity.lean#L71](../TensorFrontier/Parity.lean#L71) |
| [`Hom.Net.Flow.shadow`](#theorem-hom.net.flow.shadow) | construction | Core | [Shadow.lean#L69](../TensorFrontier/Shadow.lean#L69) |
| [`Hom.NoCancellation.degree`](#theorem-hom.nocancellation.degree) | theorem | Core | [Positive.lean#L23](../TensorFrontier/Positive.lean#L23) |
| [`Hom.NoCancellation.of_functional`](#theorem-hom.nocancellation.of_functional) | theorem | Core | [Recognition.lean#L16](../TensorFrontier/Recognition.lean#L16) |
| [`Hom.Outlook.literal`](#theorem-hom.outlook.literal) | theorem | Core | [Outlook.lean#L106](../TensorFrontier/Outlook.lean#L106) |
| [`Hom.Pattern.Logic.eval_width`](#theorem-hom.pattern.logic.eval_width) | theorem | Core | [CountingPlan.lean#L74](../TensorFrontier/CountingPlan.lean#L74) |
| [`Hom.Pattern.Plan.width`](#theorem-hom.pattern.plan.width) | theorem | Core | [ZoneConversion.lean#L106](../TensorFrontier/ZoneConversion.lean#L106) |
| [`Hom.Rectangular.Biclique.counterexample`](#theorem-hom.rectangular.biclique.counterexample) | theorem | Mathlib only | [RectSchedule.lean#L77](../TensorFrontier/RectSchedule.lean#L77) |
| [`Hom.Rectangular.Biclique.deletion`](#theorem-hom.rectangular.biclique.deletion) | theorem | Mathlib only | [RectBiclique.lean#L63](../TensorFrontier/RectBiclique.lean#L63) |
| [`Hom.Rectangular.Biclique.obstruction`](#theorem-hom.rectangular.biclique.obstruction) | theorem | Core | [RectPresentations.lean#L61](../TensorFrontier/RectPresentations.lean#L61) |
| [`Hom.Rectangular.OnePattern.all_pairs`](#theorem-hom.rectangular.onepattern.all_pairs) | theorem | Core | [SingleImplications.lean#L53](../TensorFrontier/SingleImplications.lean#L53) |
| [`Hom.Rectangular.OnePattern.cheap`](#theorem-hom.rectangular.onepattern.cheap) | theorem | Mathlib only | [SingleRectangles.lean#L46](../TensorFrontier/SingleRectangles.lean#L46) |
| [`Hom.Rectangular.OnePattern.criterion`](#theorem-hom.rectangular.onepattern.criterion) | theorem | Mathlib only | [SingleRectangles.lean#L76](../TensorFrontier/SingleRectangles.lean#L76) |
| [`Hom.Rectangular.OnePattern.lower`](#theorem-hom.rectangular.onepattern.lower) | theorem | Mathlib only | [SingleLower.lean#L46](../TensorFrontier/SingleLower.lean#L46) |
| [`Hom.Rectangular.OnePattern.necessary`](#theorem-hom.rectangular.onepattern.necessary) | theorem | Mathlib only | [SingleRectangles.lean#L58](../TensorFrontier/SingleRectangles.lean#L58) |
| [`Hom.Rectangular.OnePattern.single`](#theorem-hom.rectangular.onepattern.single) | theorem | Core | [SingleImplications.lean#L35](../TensorFrontier/SingleImplications.lean#L35) |
| [`Hom.Rectangular.OnePattern.upper`](#theorem-hom.rectangular.onepattern.upper) | theorem | Mathlib only | [SingleUpper.lean#L63](../TensorFrontier/SingleUpper.lean#L63) |
| [`Hom.Rectangular.Padding.matching`](#theorem-hom.rectangular.padding.matching) | theorem | Mathlib only | [RectSubgraphs.lean#L89](../TensorFrontier/RectSubgraphs.lean#L89) |
| [`Hom.Rectangular.Padding.normalize`](#theorem-hom.rectangular.padding.normalize) | theorem | Mathlib only | [RectNormalize.lean#L69](../TensorFrontier/RectNormalize.lean#L69) |
| [`Hom.Rectangular.Representable.circuits`](#theorem-hom.rectangular.representable.circuits) | theorem | Core | [RectRepair.lean#L42](../TensorFrontier/RectRepair.lean#L42) |
| [`Hom.Rectangular.Representable.width`](#theorem-hom.rectangular.representable.width) | theorem | Core | [RectPresentations.lean#L56](../TensorFrontier/RectPresentations.lean#L56) |
| [`Hom.Rectangular.Restriction.upper`](#theorem-hom.rectangular.restriction.upper) | theorem | Core | [RectConstruction.lean#L25](../TensorFrontier/RectConstruction.lean#L25) |
| [`Hom.Rectangular.Separate.span`](#theorem-hom.rectangular.separate.span) | theorem | Core | [RectSimulate.lean#L93](../TensorFrontier/RectSimulate.lean#L93) |
| [`Hom.Rectangular.SmallOrbits.span`](#theorem-hom.rectangular.smallorbits.span) | theorem | Core | [RectSimulate.lean#L101](../TensorFrontier/RectSimulate.lean#L101) |
| [`Hom.Rectangular.SmallOrbits.width`](#theorem-hom.rectangular.smallorbits.width) | theorem | Mathlib only | [RectWidth.lean#L101](../TensorFrontier/RectWidth.lean#L101) |
| [`Hom.Rectangular.Square.hom`](#theorem-hom.rectangular.square.hom) | theorem | Mathlib only | [RectSquareHom.lean#L34](../TensorFrontier/RectSquareHom.lean#L34) |
| [`Hom.Rectangular.Square.preserve`](#theorem-hom.rectangular.square.preserve) | theorem | Mathlib only | [RectSquareLogic.lean#L66](../TensorFrontier/RectSquareLogic.lean#L66) |
| [`Hom.Rectangular.classification`](#theorem-hom.rectangular.classification) | theorem | Mathlib only | [RectClassification.lean#L45](../TensorFrontier/RectClassification.lean#L45) |
| [`Hom.Rectangular.criterion`](#theorem-hom.rectangular.criterion) | theorem | Mathlib only | [RectSchedule.lean#L84](../TensorFrontier/RectSchedule.lean#L84) |
| [`Hom.Rectangular.orbit_iff`](#theorem-hom.rectangular.orbit_iff) | theorem | Core | [RectRepair.lean#L59](../TensorFrontier/RectRepair.lean#L59) |
| [`Hom.Rectangular.presentation_criterion`](#theorem-hom.rectangular.presentation_criterion) | theorem | Core | [RectRepair.lean#L66](../TensorFrontier/RectRepair.lean#L66) |
| [`Hom.Rectangular.separate_iff`](#theorem-hom.rectangular.separate_iff) | theorem | Core | [RectRepair.lean#L53](../TensorFrontier/RectRepair.lean#L53) |
| [`Hom.Rectangular.thin_symmetric`](#theorem-hom.rectangular.thin_symmetric) | theorem | Mathlib only | [RectFeasible.lean#L76](../TensorFrontier/RectFeasible.lean#L76) |
| [`Hom.Rectangular.unrestricted`](#theorem-hom.rectangular.unrestricted) | theorem | Core | [RectPresentations.lean#L69](../TensorFrontier/RectPresentations.lean#L69) |
| [`Hom.Shadow.grid`](#theorem-hom.shadow.grid) | theorem | Core | [ShadowCuts.lean#L66](../TensorFrontier/ShadowCuts.lean#L66) |
| [`Hom.Shadow.interval`](#theorem-hom.shadow.interval) | theorem | Core | [ShadowPath.lean#L57](../TensorFrontier/ShadowPath.lean#L57) |
| [`Hom.Shadow.tree`](#theorem-hom.shadow.tree) | theorem | Core | [ShadowCuts.lean#L83](../TensorFrontier/ShadowCuts.lean#L83) |
| [`Hom.Signed.Conditions`](#theorem-hom.signed.conditions) | construction | Core | [Recognition.lean#L36](../TensorFrontier/Recognition.lean#L36) |
| [`Hom.Signed.Tests`](#theorem-hom.signed.tests) | construction | Core | [Recognition.lean#L43](../TensorFrontier/Recognition.lean#L43) |
| [`Hom.Signed.any_representation`](#theorem-hom.signed.any_representation) | theorem | Core | [Representations.lean#L42](../TensorFrontier/Representations.lean#L42) |
| [`Hom.Signed.classification`](#theorem-hom.signed.classification) | theorem | Core | [Classification.lean#L68](../TensorFrontier/Classification.lean#L68) |
| [`Hom.Signed.classification_of_flats`](#theorem-hom.signed.classification_of_flats) | theorem | Core | [FlatInput.lean#L27](../TensorFrontier/FlatInput.lean#L27) |
| [`Hom.Signed.classification_slack`](#theorem-hom.signed.classification_slack) | theorem | Core | [Classification.lean#L76](../TensorFrontier/Classification.lean#L76) |
| [`Hom.Signed.component_classification`](#theorem-hom.signed.component_classification) | theorem | Core | [Single.lean#L40](../TensorFrontier/Single.lean#L40) |
| [`Hom.Signed.components`](#theorem-hom.signed.components) | theorem | Core | [Single.lean#L32](../TensorFrontier/Single.lean#L32) |
| [`Hom.Signed.necessity`](#theorem-hom.signed.necessity) | theorem | Core | [Necessity.lean#L36](../TensorFrontier/Necessity.lean#L36) |
| [`Hom.Signed.no_VP`](#theorem-hom.signed.no_vp) | theorem | Core | [Classification.lean#L87](../TensorFrontier/Classification.lean#L87) |
| [`Hom.Signed.pathwidth`](#theorem-hom.signed.pathwidth) | theorem | Core | [FlatInput.lean#L42](../TensorFrontier/FlatInput.lean#L42) |
| [`Hom.Signed.positive_classification`](#theorem-hom.signed.positive_classification) | theorem | Core | [PositiveWidth.lean#L87](../TensorFrontier/PositiveWidth.lean#L87) |
| [`Hom.Signed.positive_lower`](#theorem-hom.signed.positive_lower) | theorem | Core | [PositiveWidth.lean#L63](../TensorFrontier/PositiveWidth.lean#L63) |
| [`Hom.Signed.recognition`](#theorem-hom.signed.recognition) | theorem | Core | [Recognition.lean#L52](../TensorFrontier/Recognition.lean#L52) |
| [`Hom.Signed.representation`](#theorem-hom.signed.representation) | theorem | Core | [Representations.lean#L60](../TensorFrontier/Representations.lean#L60) |
| [`Hom.Signed.representation_positive`](#theorem-hom.signed.representation_positive) | theorem | Core | [Representations.lean#L71](../TensorFrontier/Representations.lean#L71) |
| [`Hom.Signed.representation_slack`](#theorem-hom.signed.representation_slack) | theorem | Core | [Representations.lean#L66](../TensorFrontier/Representations.lean#L66) |
| [`Hom.Signed.rigid`](#theorem-hom.signed.rigid) | theorem | Core | [RigidSymmetry.lean#L80](../TensorFrontier/RigidSymmetry.lean#L80) |
| [`Hom.Signed.rigid_ordinary`](#theorem-hom.signed.rigid_ordinary) | theorem | Core | [RigidSymmetry.lean#L96](../TensorFrontier/RigidSymmetry.lean#L96) |
| [`Hom.Signed.rigid_positive`](#theorem-hom.signed.rigid_positive) | theorem | Core | [RigidSymmetry.lean#L88](../TensorFrontier/RigidSymmetry.lean#L88) |
| [`Hom.Signed.rigid_slack`](#theorem-hom.signed.rigid_slack) | theorem | Core | [RigidSymmetry.lean#L84](../TensorFrontier/RigidSymmetry.lean#L84) |
| [`Hom.Signed.subexponential_lower`](#theorem-hom.signed.subexponential_lower) | theorem | Core | [Classification.lean#L52](../TensorFrontier/Classification.lean#L52) |
| [`Hom.Signed.symmetric`](#theorem-hom.signed.symmetric) | theorem | Core | [SymmetricResults.lean#L21](../TensorFrontier/SymmetricResults.lean#L21) |
| [`Hom.Signed.symmetric_ordinary`](#theorem-hom.signed.symmetric_ordinary) | theorem | Core | [SymmetricResults.lean#L39](../TensorFrontier/SymmetricResults.lean#L39) |
| [`Hom.Signed.symmetric_positive`](#theorem-hom.signed.symmetric_positive) | theorem | Core | [SymmetricResults.lean#L29](../TensorFrontier/SymmetricResults.lean#L29) |
| [`Hom.Signed.symmetric_slack`](#theorem-hom.signed.symmetric_slack) | theorem | Core | [SymmetricResults.lean#L25](../TensorFrontier/SymmetricResults.lean#L25) |
| [`Hom.Signed.treedepth`](#theorem-hom.signed.treedepth) | theorem | Core | [FlatInput.lean#L47](../TensorFrontier/FlatInput.lean#L47) |
| [`Hom.Signed.treewidth`](#theorem-hom.signed.treewidth) | theorem | Core | [FlatInput.lean#L37](../TensorFrontier/FlatInput.lean#L37) |
| [`Hom.Signed.unbounded_treewidth`](#theorem-hom.signed.unbounded_treewidth) | theorem | Core | [FlatInput.lean#L32](../TensorFrontier/FlatInput.lean#L32) |
| [`Hom.Signed.unlimited_lower`](#theorem-hom.signed.unlimited_lower) | theorem | Core | [Classification.lean#L59](../TensorFrontier/Classification.lean#L59) |
| [`Hom.Single.classification`](#theorem-hom.single.classification) | theorem | Core | [Single.lean#L109](../TensorFrontier/Single.lean#L109) |
| [`Hom.Single.representation`](#theorem-hom.single.representation) | theorem | Core | [Representations.lean#L90](../TensorFrontier/Representations.lean#L90) |
| [`Hom.Single.rigid`](#theorem-hom.single.rigid) | theorem | Core | [RigidSymmetry.lean#L92](../TensorFrontier/RigidSymmetry.lean#L92) |
| [`Hom.Single.symmetric`](#theorem-hom.single.symmetric) | theorem | Core | [SymmetricResults.lean#L35](../TensorFrontier/SymmetricResults.lean#L35) |
| [`Hom.Single.symmetry`](#theorem-hom.single.symmetry) | theorem | Core | [Outlook.lean#L19](../TensorFrontier/Outlook.lean#L19) |
| [`Hom.Sweep.excluded`](#theorem-hom.sweep.excluded) | theorem | Core | [Forest.lean#L75](../TensorFrontier/Forest.lean#L75) |
| [`Hom.Sym.Action.support_bound`](#theorem-hom.sym.action.support_bound) | theorem | Mathlib only | [OrbitGrowth.lean#L105](../TensorFrontier/OrbitGrowth.lean#L105) |
| [`Hom.Sym.DAG.Trace.bound`](#theorem-hom.sym.dag.trace.bound) | theorem | Core | [GateNames.lean#L109](../TensorFrontier/GateNames.lean#L109) |
| [`Hom.Sym.DAG.data_small`](#theorem-hom.sym.dag.data_small) | theorem | Core | [GateNames.lean#L57](../TensorFrontier/GateNames.lean#L57) |
| [`Hom.Sym.DAG.expanded`](#theorem-hom.sym.dag.expanded) | theorem | Core | [CircuitExpansion.lean#L106](../TensorFrontier/CircuitExpansion.lean#L106) |
| [`Hom.Sym.DAG.unique`](#theorem-hom.sym.dag.unique) | theorem | Core | [Rigid.lean#L30](../TensorFrontier/Rigid.lean#L30) |
| [`Hom.Sym.Expr.graphs`](#theorem-hom.sym.expr.graphs) | theorem | Core | [ExpressionGraph.lean#L91](../TensorFrontier/ExpressionGraph.lean#L91) |
| [`Hom.Sym.Marked.kind`](#theorem-hom.sym.marked.kind) | theorem | Core | [MarkedKind.lean#L79](../TensorFrontier/MarkedKind.lean#L79) |
| [`Hom.Sym.Marked.rigid`](#theorem-hom.sym.marked.rigid) | theorem | Core | [Rigid.lean#L49](../TensorFrontier/Rigid.lean#L49) |
| [`Hom.Sym.Marked.rooted`](#theorem-hom.sym.marked.rooted) | theorem | Core | [MarkedKind.lean#L49](../TensorFrontier/MarkedKind.lean#L49) |
| [`Hom.Sym.Marked.small`](#theorem-hom.sym.marked.small) | theorem | Core | [MarkedKind.lean#L88](../TensorFrontier/MarkedKind.lean#L88) |
| [`Hom.Sym.Provides.addressed`](#theorem-hom.sym.provides.addressed) | theorem | Core | [GateLayers.lean#L115](../TensorFrontier/GateLayers.lean#L115) |
| [`Hom.Sym.Scoped.average`](#theorem-hom.sym.scoped.average) | theorem | Core | [OneName.lean#L92](../TensorFrontier/OneName.lean#L92) |
| [`Hom.Sym.Symmetric.representable`](#theorem-hom.sym.symmetric.representable) | theorem | Core | [SymmetricLower.lean#L81](../TensorFrontier/SymmetricLower.lean#L81) |
| [`Hom.Sym.characterization`](#theorem-hom.sym.characterization) | theorem | Core | [SymmetricUpper.lean#L83](../TensorFrontier/SymmetricUpper.lean#L83) |
| [`Hom.Sym.context_table`](#theorem-hom.sym.context_table) | theorem | Core | [GatePlans.lean#L97](../TensorFrontier/GatePlans.lean#L97) |
| [`Hom.Sym.pattern_upper`](#theorem-hom.sym.pattern_upper) | theorem | Core | [SymmetricUpper.lean#L48](../TensorFrontier/SymmetricUpper.lean#L48) |
| [`Hom.Sym.presentation_upper`](#theorem-hom.sym.presentation_upper) | theorem | Core | [SymmetricUpper.lean#L69](../TensorFrontier/SymmetricUpper.lean#L69) |
| [`Hom.Sym.product_of_powers`](#theorem-hom.sym.product_of_powers) | theorem | Mathlib only | [SymmetricProducts.lean#L44](../TensorFrontier/SymmetricProducts.lean#L44) |
| [`Hom.Sym.rigid_characterization`](#theorem-hom.sym.rigid_characterization) | theorem | Core | [RigidSymmetry.lean#L61](../TensorFrontier/RigidSymmetry.lean#L61) |
| [`Hom.Sym.rigid_iff`](#theorem-hom.sym.rigid_iff) | theorem | Core | [RigidSymmetry.lean#L72](../TensorFrontier/RigidSymmetry.lean#L72) |
| [`Hom.Sym.rigid_upper`](#theorem-hom.sym.rigid_upper) | theorem | Core | [RigidSymmetry.lean#L54](../TensorFrontier/RigidSymmetry.lean#L54) |
| [`Hom.actual_degree`](#theorem-hom.actual_degree) | theorem | Mathlib only | [ActualDegree.lean#L54](../TensorFrontier/ActualDegree.lean#L54) |
| [`Hom.exclusion`](#theorem-hom.exclusion) | theorem | Core | [ExcludedGrid.lean#L52](../TensorFrontier/ExcludedGrid.lean#L52) |
| [`Hom.forest_theorem`](#theorem-hom.forest_theorem) | theorem | Core | [Forest.lean#L101](../TensorFrontier/Forest.lean#L101) |
| [`Hom.grid_of_crossing`](#theorem-hom.grid_of_crossing) | theorem | Core | [ExcludedGrid.lean#L21](../TensorFrontier/ExcludedGrid.lean#L21) |
| [`Hom.grid_theorem`](#theorem-hom.grid_theorem) | theorem | Core | [ExcludedGrid.lean#L41](../TensorFrontier/ExcludedGrid.lean#L41) |
| [`Hom.obstruction`](#theorem-hom.obstruction) | theorem | Core | [Obstruction.lean#L10](../TensorFrontier/Obstruction.lean#L10) |
| [`Hom.recover_positive`](#theorem-hom.recover_positive) | theorem | Core | [Positive.lean#L56](../TensorFrontier/Positive.lean#L56) |
| [`Hom.short_of_width`](#theorem-hom.short_of_width) | theorem | Core | [Exclusion.lean#L75](../TensorFrontier/Exclusion.lean#L75) |
| [`Hom.small_side_support`](#theorem-hom.small_side_support) | theorem | Mathlib only | [SmallSide.lean#L92](../TensorFrontier/SmallSide.lean#L92) |
| [`Hom.width_upper`](#theorem-hom.width_upper) | theorem | Core | [Dynamic.lean#L83](../TensorFrontier/Dynamic.lean#L83) |

<a id="theorem-hom.inj.cover.pins.width"></a>

### [`Hom.Inj.Cover.Pins.width`](../TensorFrontier/InjectivePresentation.lean#L20)

```lean
∀ {G : TensorFrontier.Hom.Pattern} (p : TensorFrontier.Hom.Inj.Cover.Pins G)
  (m : TensorFrontier.Model), G.Width m (p.L.card + p.R.card + 1)
```

112 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.cover.branches"></a>

### [`Hom.Inj.Cover.branches`](../TensorFrontier/CoverSum.lean#L18)

```lean
∀ {G : TensorFrontier.Hom.Pattern} {X Y R : Type} [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : CommSemiring R] (P : TensorFrontier.Hom.Inj.Cover.Pins G) (Z : X → Y → R),
  TensorFrontier.Hom.Inj.Simple G →
    TensorFrontier.Hom.Inj.evaluate G Z = ∑ x, ∑ y, TensorFrontier.Hom.Inj.Cover.branch P Z x y
```

47 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.cover.pins"></a>

### [`Hom.Inj.Cover.pins`](../TensorFrontier/MatchingCover.lean#L25)

```lean
∀ {G : TensorFrontier.Hom.Pattern} {k : ℕ},
  ¬TensorFrontier.Hom.Inj.Matching G k → ∃ P, P.L.card < k ∧ P.R.card < k
```

16 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.cover.place_grid"></a>

### [`Hom.Inj.Cover.place_grid`](../TensorFrontier/TypeInjection.lean#L45)

```lean
∀ {A X T F σ : Type} [inst : Fintype A] [inst_1 : Fintype X] [inst_2 : Fintype T]
  [inst_3 : Field F] [Infinite F] (t : A → T) (W : X → T → MvPolynomial σ F) (z : A ↪ X),
  ∃ y a,
    TensorFrontier.Hom.Inj.Cover.placement t W =
      ∑ u,
        TensorFrontier.Hom.Inj.Cover.layer (TensorFrontier.Hom.Inj.Cover.blank W) (y u) *
          MvPolynomial.C (a u)
```

39 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.cover.upper"></a>

### [`Hom.Inj.Cover.upper`](../TensorFrontier/CoverFormula.lean#L77)

```lean
∀ {G : TensorFrontier.Hom.Pattern} {F : Type} [inst : Field F] {k : ℕ} [Infinite F],
  TensorFrontier.Hom.Inj.Simple G →
    ¬TensorFrontier.Hom.Inj.Matching G k →
      ∀ (c : F) (n m : ℕ) (M : TensorFrontier.Model),
        M.computes (TensorFrontier.Hom.Inj.Cover.budget k (n + m))
          (MvPolynomial.C c * TensorFrontier.Hom.Inj.poly G F n m)
```

193 local declarations including the result. External theorems [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046)

<a id="theorem-hom.inj.cover.width"></a>

### [`Hom.Inj.Cover.width`](../TensorFrontier/CoverLogic.lean#L51)

```lean
∀ {n m d : ℕ} {G : TensorFrontier.Hom.Pattern} (P : TensorFrontier.Hom.Inj.Cover.Pins G),
  TensorFrontier.Hom.Inj.Simple G →
    P.L.card + P.R.card < d →
      ∀ (c : ℚ),
        TensorFrontier.Counting.WidthLE d fun X => c * TensorFrontier.Hom.Inj.evaluate G X
```

123 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.family.classification"></a>

### [`Hom.Inj.Family.classification`](../TensorFrontier/SubgraphClassification.lean#L60)

```lean
∀ {I F : Type} [inst : Field F] {P : TensorFrontier.Hom.Inj.Family I} {c : I → F} [CharZero F],
  TensorFrontier.Flats F →
    ∀ (M : TensorFrontier.Model),
      P.PowerGap → (∀ (i : I), c i ≠ 0) → (P.Exact c M ↔ P.Bounded) ∧ (P.Border c M ↔ P.Bounded)
```

905 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.inj.family.logic"></a>

### [`Hom.Inj.Family.logic`](../TensorFrontier/SubgraphLogic.lean#L28)

```lean
∀ {I : Type} {P : TensorFrontier.Hom.Inj.Family I} {a : I → ℚ},
  P.Growing → (∀ (i : I), a i ≠ 0) → (P.Logical a ↔ P.Bounded)
```

397 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.merge.expansion"></a>

### [`Hom.Inj.Merge.expansion`](../TensorFrontier/QuotientSum.lean#L47)

```lean
∀ {F : Type} [inst : Field F] (G : TensorFrontier.Hom.Pattern) (c : F) (n : ℕ),
  MvPolynomial.C c * TensorFrontier.Hom.Inj.poly G F n n =
    TensorFrontier.Hom.source (TensorFrontier.Hom.Inj.Merge.compressed G)
      (TensorFrontier.Hom.Inj.Merge.sign G c) n
```

45 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.merge.sieve"></a>

### [`Hom.Inj.Merge.sieve`](../TensorFrontier/CollisionQuotient.lean#L82)

```lean
∀ {A X R : Type} [inst : Fintype A] [inst_1 : Fintype X] [inst_2 : CommRing R] (w : (A → X) → R),
  ∑ z, w ⇑z = ∑ D, (-1) ^ Finset.card D * ∑ v, w (v ∘ TensorFrontier.Hom.Inj.Merge.proj D)
```

20 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.parity.parity_game"></a>

### [`Hom.Inj.Parity.parity_game`](../TensorFrontier/ParityGame.lean#L67)

```lean
∀ {d k n m : ℕ} (o : Fin k) (L : TensorFrontier.Hom.Inj.Parity.Palette k n)
  (R : TensorFrontier.Hom.Inj.Parity.Palette k m) (c : TensorFrontier.Hom.Inj.Parity.Row k),
  d + 1 < k →
    ∀ (X Y : TensorFrontier.Counting.Table n m),
      (∀ (D : TensorFrontier.Hom.Inj.Parity.Matrix k),
          TensorFrontier.Hom.Inj.Parity.Correct c D →
            ∀ (a : Fin n) (b : Fin m),
              D (L.shade a) (R.shade b) = D (R.shade b) (L.shade a) →
                X a b = Y ((L.send D) a) ((R.send D) b)) →
        TensorFrontier.Counting.Indist d X Y
```

65 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.parity.separates"></a>

### [`Hom.Inj.Parity.separates`](../TensorFrontier/ParityObstruction.lean#L41)

```lean
∀ {k : ℕ} {G : TensorFrontier.Hom.Pattern},
  TensorFrontier.Hom.Inj.Matching G (TensorFrontier.Hom.Inj.Sq k) →
    ∀ (o : Fin k),
      TensorFrontier.Hom.Inj.filtered G (TensorFrontier.Hom.Inj.Parity.test 0) ≠
        TensorFrontier.Hom.Inj.filtered G
          (TensorFrontier.Hom.Inj.Parity.test (TensorFrontier.Hom.Inj.Parity.unitBit o 1))
```

112 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.parity.twin"></a>

### [`Hom.Inj.Parity.twin`](../TensorFrontier/ParityBoards.lean#L46)

```lean
∀ {d k n m : ℕ} {p r : TensorFrontier.Hom.Inj.param} (o : Fin k)
  (e : TensorFrontier.Hom.Inj.Parity.Token k p ↪ Fin n)
  (f : TensorFrontier.Hom.Inj.Parity.Token k r ↪ Fin m) (c : TensorFrontier.Hom.Inj.Parity.Row k)
  (W : Finset (TensorFrontier.Hom.Inj.Pair k)) (u : ℚ),
  d + 1 < k →
    TensorFrontier.Counting.Indist d (TensorFrontier.Hom.Inj.Parity.board e f 0 W u)
      (TensorFrontier.Hom.Inj.Parity.board e f c W u)
```

110 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.saturated.series.deletions.exact"></a>

### [`Hom.Inj.Saturated.Series.Deletions.exact`](../TensorFrontier/DeletionArithmetic.lean#L49)

```lean
∀ {I F : Type} [inst : Field F] {P : TensorFrontier.Hom.Inj.Saturated.Series I} [Infinite F],
  P.Deletions → ∀ (c : I → F) (m : TensorFrontier.Model), P.Exact c m
```

210 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046)

<a id="theorem-hom.inj.saturated.series.hard"></a>

### [`Hom.Inj.Saturated.Series.hard`](../TensorFrontier/DeletionArithmetic.lean#L69)

```lean
∀ {I F : Type} [inst : Field F] {P : TensorFrontier.Hom.Inj.Saturated.Series I} {c : I → F}
  [CharZero F],
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model),
      P.FewTypes → P.Large → (∀ (i : I), c i ≠ 0) → ¬P.Exact c m ∧ ¬P.Border c m
```

871 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.inj.saturated.series.logic"></a>

### [`Hom.Inj.Saturated.Series.logic`](../TensorFrontier/DeletionLogic.lean#L71)

```lean
∀ {I : Type} {P : TensorFrontier.Hom.Inj.Saturated.Series I} {a : I → ℚ},
  P.FewTypes → (∀ (i : I), a i ≠ 0) → (P.Logical a ↔ P.Deletions)
```

491 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.saturated.clique_projection"></a>

### [`Hom.Inj.Saturated.clique_projection`](../TensorFrontier/SaturatedClique.lean#L32)

```lean
∀ {X Y F : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Field F] {M : X → Y → Bool}
  {k q : ℕ} [CharZero F] (L : TensorFrontier.Hom.Inj.Saturated.Layout M k q),
  0 < k →
    ∀ {c : F},
      c ≠ 0 →
        ∃ w,
          (∀ (x : TensorFrontier.Robust.Word k q), w x ≠ 0) ∧
            TensorFrontier.Quadratic
              (TensorFrontier.Hom.Inj.Saturated.cost k
                (TensorFrontier.Hom.Inj.Saturated.cells X Y))
              (MvPolynomial.C c * TensorFrontier.Hom.Inj.Saturated.polynomial M F)
              (TensorFrontier.Robust.polynomial 2 w)
```

251 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.saturated.counting_forces_deletion"></a>

### [`Hom.Inj.Saturated.counting_forces_deletion`](../TensorFrontier/TypeObstruction.lean#L79)

```lean
∀ {n m d : ℕ} {M : Fin n → Fin m → Bool} {D : ℕ},
  (TensorFrontier.Hom.Inj.Saturated.types M).card ≤ D →
    ∀ {a : ℚ},
      a ≠ 0 →
        (TensorFrontier.Counting.WidthLE d fun X =>
            a * TensorFrontier.Hom.Inj.Saturated.calculate M X) →
          TensorFrontier.Hom.Inj.Saturated.Thin M (TensorFrontier.Hom.Inj.Saturated.forced D d)
```

360 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.saturated.layout_or_thin"></a>

### [`Hom.Inj.Saturated.layout_or_thin`](../TensorFrontier/ReservedSlots.lean#L74)

```lean
∀ {X Y : Type} [inst : Fintype X] {M : X → Y → Bool} [inst_1 : Fintype Y] {D : ℕ} (k q : ℕ)
  [NeZero q],
  (TensorFrontier.Hom.Inj.Saturated.types M).card ≤ D →
    (TensorFrontier.Hom.Inj.Saturated.types (Function.swap M)).card ≤ D →
      Nonempty (TensorFrontier.Hom.Inj.Saturated.Layout M k q) ∨
        TensorFrontier.Hom.Inj.Saturated.Thin M (TensorFrontier.Hom.Inj.Saturated.threshold D k q)
```

50 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.saturated.lower"></a>

### [`Hom.Inj.Saturated.lower`](../TensorFrontier/SaturatedLower.lean#L32)

```lean
∀ {F : Type} [inst : Field F] [CharZero F],
  TensorFrontier.Flats F →
    ∀ (D p a b : ℕ),
      ∃ N,
        ∀ g ≥ N,
          ∀ (n m : ℕ) (M : Fin n → Fin m → Bool) (c : F),
            c ≠ 0 →
              (TensorFrontier.Hom.Inj.Saturated.types M).card ≤ D →
                n + m ≤ g ^ p →
                  ¬TensorFrontier.Hom.Inj.Saturated.Thin M g →
                    ¬TensorFrontier.Model.circuit.border
                        (TensorFrontier.Hom.Inj.Saturated.degree M) (a * (n + m) ^ b)
                        (MvPolynomial.C c * TensorFrontier.Hom.Inj.Saturated.polynomial M F)
```

851 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.inj.saturated.thin_iff"></a>

### [`Hom.Inj.Saturated.thin_iff`](../TensorFrontier/MatrixDeletion.lean#L46)

```lean
∀ {X Y : Type} (M : X → Y → Bool) (t : ℕ),
  TensorFrontier.Hom.Inj.Saturated.Thin M t ↔
    ∃ U V,
      U.card + V.card ≤ t ∧
        ∀ a ∉ U, ∀ b ∉ U, ∀ c ∉ V, ∀ d ∉ V, TensorFrontier.Hom.Inj.Saturated.mixed M a b c d = 0
```

9 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.saturated.thin_logic"></a>

### [`Hom.Inj.Saturated.thin_logic`](../TensorFrontier/DeletionLogic.lean#L37)

```lean
∀ {n m : ℕ} {M : Fin n → Fin m → Bool} {t : ℕ},
  TensorFrontier.Hom.Inj.Saturated.Thin M t →
    ∀ (a : ℚ),
      TensorFrontier.Counting.WidthLE (t + 2) fun X =>
        a * TensorFrontier.Hom.Inj.Saturated.calculate M X
```

163 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.saturated.upper"></a>

### [`Hom.Inj.Saturated.upper`](../TensorFrontier/DeletionFormula.lean#L76)

```lean
∀ {X Y F : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Field F] (M : X → Y → Bool)
  {k : ℕ} [Infinite F],
  TensorFrontier.Hom.Inj.Saturated.Thin M k →
    ∀ (c : F) (model : TensorFrontier.Model),
      model.computes (TensorFrontier.Hom.Inj.Saturated.budget k (Fintype.card X + Fintype.card Y))
        (MvPolynomial.C c * TensorFrontier.Hom.Inj.Saturated.polynomial M F)
```

199 local declarations including the result. External theorems [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046)

<a id="theorem-hom.inj.clone_transfer"></a>

### [`Hom.Inj.clone_transfer`](../TensorFrontier/CloneReduction.lean#L85)

```lean
∀ {T F σ : Type} [inst : Fintype T] [inst_1 : Field F] {s k n m : ℕ}
  (G : TensorFrontier.Hom.Pattern) [CharZero F] (Z : Option T → Option T → MvPolynomial σ F),
  (∀ (i j : Option T), (Z i j).totalDegree ≤ 2) →
    s ≤ G.l →
      s ≤ G.r →
        G.l + s * Fintype.card T ≤ n →
          G.r + s * Fintype.card T ≤ m →
            TensorFrontier.Quadratic (TensorFrontier.Hom.Inj.cloneCost G s)
              (TensorFrontier.Hom.Inj.poly G F n m) (TensorFrontier.Hom.Inj.selected G s k Z)
```

94 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.color_select"></a>

### [`Hom.Inj.color_select`](../TensorFrontier/ColorFilter.lean#L90)

```lean
∀ {E J σ F : Type} [inst : Fintype E] [inst_1 : Fintype J] [inst_2 : Field F] (tag : E → Option J)
  (v : E → MvPolynomial σ F) (D : Finset F) (a : F → F),
  (∀ r < Fintype.card E + 1, ∑ t ∈ D, a t * t ^ r = if r = Fintype.card J then 1 else 0) →
    ∑ W,
        MvPolynomial.C ((-1) ^ W.card) *
          ∑ u ∈ D, MvPolynomial.C (a u) * TensorFrontier.Hom.Inj.product tag v W u =
      ∑ S, if TensorFrontier.Hom.Inj.colorful tag S then ∏ e ∈ S, v e else 0
```

21 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.count_lifts"></a>

### [`Hom.Inj.count_lifts`](../TensorFrontier/CloneFibers.lean#L88)

```lean
∀ {A T : Type} [inst : Fintype A] [inst_1 : Fintype T] (cap : T → ℕ) (f : A → T),
  Fintype.card { g // TensorFrontier.Hom.Inj.labels g = f } =
    TensorFrontier.Hom.Inj.multiplicity cap f
```

27 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.counting_lower"></a>

### [`Hom.Inj.counting_lower`](../TensorFrontier/MatchingWidth.lean#L42)

```lean
∀ {G : TensorFrontier.Hom.Pattern} {d k n m : ℕ},
  d + 1 < k →
    TensorFrontier.Hom.Inj.Matching G (k ^ 2) →
      G.l + k ^ 3 * 2 ^ k ≤ n →
        G.r + k ^ 3 * 2 ^ k ≤ m →
          ∀ (a : ℚ),
            a ≠ 0 →
              ¬TensorFrontier.Counting.WidthLE d fun X => a * TensorFrontier.Hom.Inj.evaluate G X
```

293 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.extract"></a>

### [`Hom.Inj.extract`](../TensorFrontier/MatchingCost.lean#L61)

```lean
∀ {G : TensorFrontier.Hom.Pattern} {k q n m x z : ℕ} {F : Type} [inst : Field F] [NeZero q]
  [CharZero F] {c : F},
  c ≠ 0 →
    TensorFrontier.Hom.Inj.Matching G (TensorFrontier.Hom.Inj.Sq k) →
      G.l + TensorFrontier.Hom.Inj.Sq k * Fintype.card (TensorFrontier.Hom.Inj.Label k q) ≤ n →
        G.r + TensorFrontier.Hom.Inj.Sq k * Fintype.card (TensorFrontier.Hom.Inj.Label k q) ≤ m →
          TensorFrontier.Hom.Inj.threshold k ≤ q →
            n + m ≤ x →
              G.deg ≤ x →
                ∀ {s : ℕ},
                  s ≤ z →
                    TensorFrontier.Model.circuit.border G.deg s
                        (MvPolynomial.C c * TensorFrontier.Hom.Inj.poly G F n m) →
                      ∃ w,
                        (∀ (y : TensorFrontier.Robust.Word k q), w y ≠ 0) ∧
                          TensorFrontier.Model.circuit.border
                            (Fintype.card (TensorFrontier.Robust.Slot k 2))
                            (TensorFrontier.Hom.Inj.estimate x q z)
                            (TensorFrontier.Robust.polynomial 2 w)
```

377 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060)

<a id="theorem-hom.inj.filter_project"></a>

### [`Hom.Inj.filter_project`](../TensorFrontier/MatchingProjection.lean#L96)

```lean
∀ {k q n m : ℕ} {F σ : Type} [inst : Field F] (G : TensorFrontier.Hom.Pattern) [CharZero F]
  (T : TensorFrontier.Hom.Inj.Table k q σ F),
  (∀ (i j : TensorFrontier.Hom.Inj.Label k q), (T i j).totalDegree ≤ 2) →
    TensorFrontier.Hom.Inj.Sq k ≤ G.l →
      TensorFrontier.Hom.Inj.Sq k ≤ G.r →
        G.l + TensorFrontier.Hom.Inj.Sq k * Fintype.card (TensorFrontier.Hom.Inj.Label k q) ≤ n →
          G.r + TensorFrontier.Hom.Inj.Sq k * Fintype.card (TensorFrontier.Hom.Inj.Label k q) ≤
              m →
            TensorFrontier.Quadratic (TensorFrontier.Hom.Inj.overhead G k)
              (TensorFrontier.Hom.Inj.poly G F n m) (TensorFrontier.Hom.Inj.filtered G T)
```

138 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.logic_of_presentation"></a>

### [`Hom.Inj.logic_of_presentation`](../TensorFrontier/InjectivePresentation.lean#L58)

```lean
∀ {G : TensorFrontier.Hom.Pattern} {n k : ℕ} {m : TensorFrontier.Model} {F : Type}
  [inst : Field F] [CharZero F] {c : F},
  c ≠ 0 →
    TensorFrontier.Hom.Presented m k (MvPolynomial.C c * TensorFrontier.Hom.Inj.poly G F n n) →
      TensorFrontier.Counting.WidthLE (k + 1) fun X => TensorFrontier.Hom.Inj.evaluate G X
```

191 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.inj.lower"></a>

### [`Hom.Inj.lower`](../TensorFrontier/MatchingLower.lean#L38)

```lean
∀ {F : Type} [inst : Field F] [CharZero F],
  TensorFrontier.Flats F →
    ∀ (p a b : ℕ),
      ∃ K N,
        ∀ g ≥ N,
          ∀ (n m : ℕ) (G : TensorFrontier.Hom.Pattern) (c : F),
            c ≠ 0 →
              G.l + g ≤ n →
                G.r + g ≤ m →
                  n + m ≤ g ^ p →
                    G.deg ≤ g ^ p →
                      TensorFrontier.Hom.Inj.Matching G K →
                        ¬TensorFrontier.Model.circuit.border G.deg (a * (n + m) ^ b)
                            (MvPolynomial.C c * TensorFrontier.Hom.Inj.poly G F n m)
```

780 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.inj.mass_pos"></a>

### [`Hom.Inj.mass_pos`](../TensorFrontier/MatchingWitness.lean#L83)

```lean
∀ {G : TensorFrontier.Hom.Pattern} {k q : ℕ} [inst : NeZero q],
  TensorFrontier.Hom.Inj.Matching G (TensorFrontier.Hom.Inj.Sq k) →
    ∀ (a b : Fin k → Fin q), 0 < TensorFrontier.Hom.Inj.mass G a b
```

57 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.matching_project"></a>

### [`Hom.Inj.matching_project`](../TensorFrontier/MatchingClique.lean#L83)

```lean
∀ {G : TensorFrontier.Hom.Pattern} {k q n m : ℕ} {F : Type} [inst : Field F] [NeZero q]
  [CharZero F],
  TensorFrontier.Hom.Inj.Matching G (TensorFrontier.Hom.Inj.Sq k) →
    G.l + TensorFrontier.Hom.Inj.Sq k * Fintype.card (TensorFrontier.Hom.Inj.Label k q) ≤ n →
      G.r + TensorFrontier.Hom.Inj.Sq k * Fintype.card (TensorFrontier.Hom.Inj.Label k q) ≤ m →
        ∀ {c : F},
          c ≠ 0 →
            ∃ w,
              (∀ (x : TensorFrontier.Robust.Word k q), w x ≠ 0) ∧
                TensorFrontier.Quadratic (TensorFrontier.Hom.Inj.overhead G k)
                  (MvPolynomial.C c * TensorFrontier.Hom.Inj.poly G F n m)
                  (TensorFrontier.Robust.polynomial 2 w)
```

216 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.pool_leading"></a>

### [`Hom.Inj.pool_leading`](../TensorFrontier/ClonePolynomial.lean#L89)

```lean
∀ {A T F : Type} [inst : Fintype A] [inst_1 : Fintype T] [inst_2 : Field F] (f : A → Option T)
  {k : ℕ},
  k ≤ (TensorFrontier.Hom.Inj.used f).card →
    (TensorFrontier.Hom.Inj.pool F f).coeff k =
      if (TensorFrontier.Hom.Inj.used f).card = k then
        (-1) ^ (TensorFrontier.Hom.Inj.active f - k) * ↑(TensorFrontier.Hom.Inj.ways f)
      else 0
```

18 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.selectors"></a>

### [`Hom.Inj.selectors`](../TensorFrontier/CloneSamples.lean#L54)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (A T : Type) [inst_2 : Fintype A] [inst_3 : Fintype T]
  (k s : ℕ),
  s ≤ Fintype.card A →
    ∃ w,
      ∀ (f : A → Option T),
        ∑ p ∈ TensorFrontier.Hom.Inj.grid (Fintype.card A) s,
            w p * ↑(TensorFrontier.Hom.Inj.multiplicity (TensorFrontier.Hom.Inj.capacity T p) f) =
          TensorFrontier.Hom.Inj.factor F k s f
```

24 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.inj.simple_lower"></a>

### [`Hom.Inj.simple_lower`](../TensorFrontier/MatchingLower.lean#L67)

```lean
∀ {F : Type} [inst : Field F] [CharZero F],
  TensorFrontier.Flats F →
    ∀ (p a b : ℕ),
      ∃ K N,
        ∀ g ≥ N,
          ∀ (n m : ℕ) (G : TensorFrontier.Hom.Pattern) (c : F),
            c ≠ 0 →
              TensorFrontier.Hom.Inj.Simple G →
                G.l + g ≤ n →
                  G.r + g ≤ m →
                    n + m ≤ g ^ p →
                      TensorFrontier.Hom.Inj.Matching G K →
                        ¬TensorFrontier.Model.circuit.border G.deg (a * (n + m) ^ b)
                            (MvPolynomial.C c * TensorFrontier.Hom.Inj.poly G F n m)
```

785 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.inj.square_orbits"></a>

### [`Hom.Inj.square_orbits`](../TensorFrontier/SubgraphOrbits.lean#L22)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] (m : TensorFrontier.Model)
  (G : ℕ → TensorFrontier.Hom.Pattern) (c : ℕ → F),
  (∀ (n : ℕ), c n ≠ 0) →
    (∀ (g : ℕ), ∃ N, ∀ n ≥ N, (G n).l + g ≤ n ∧ (G n).r + g ≤ n) →
      have p := fun n => MvPolynomial.C (c n) * TensorFrontier.Hom.Inj.poly (G n) F n n;
      have b := ∃ K, ∀ (n : ℕ), ¬TensorFrontier.Hom.Inj.Matching (G n) K;
      (TensorFrontier.Hom.Representable m p ↔ b) ∧
        (TensorFrontier.Hom.Sym.Symmetric m p ↔ b) ∧
          (TensorFrontier.Hom.Sym.RigidSymmetric m p ↔ b)
```

1102 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.kit.detects"></a>

### [`Hom.Kit.detects`](../TensorFrontier/Detection.lean#L41)

```lean
∀ {K T : Type} [inst : Field K] [inst_1 : Fintype T] {G : T → TensorFrontier.Hom.Pattern}
  {c : T → K} {k n : ℕ} (D : TensorFrontier.Hom.Kit) [CharZero K],
  D.slotsUsed ≤ n →
    (∃ v, D.live G c k v) → TensorFrontier.Hom.Detects D.S (TensorFrontier.Hom.source G c n)
```

318 local declarations including the result. External theorems [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E076](DEPENDENCIES.md#e076)

<a id="theorem-hom.kit.distinct_live"></a>

### [`Hom.Kit.distinct_live`](../TensorFrontier/DistinctRegime.lean#L17)

```lean
∀ (D : TensorFrontier.Hom.Kit) {K T : Type} [inst : Field K] [inst_1 : Fintype T]
  {G : T → TensorFrontier.Hom.Pattern} [CharZero K] (c : T → K),
  (∀ (j : T), c j ≠ 0) →
    ∀ {i : T} {B : ℕ},
      TensorFrontier.Hom.Reduced G →
        TensorFrontier.Hom.Kit.Maximal D.S G B i →
          D.S.Eligible (G i) B →
            (G i).l ≤ D.ordinary →
              (G i).r ≤ D.ordinary →
                2 * B ≤ D.q * D.serial → 0 < D.extra → ∃ k ≤ B, ∃ w, D.live G c k w
```

167 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.kit.extraction"></a>

### [`Hom.Kit.extraction`](../TensorFrontier/Extract.lean#L92)

```lean
∀ (D : TensorFrontier.Hom.Kit) {K T : Type} [inst : Field K] [inst_1 : Fintype T]
  {G : T → TensorFrontier.Hom.Pattern} {k : ℕ} (d : ℕ) [CharZero K] {n : ℕ},
  D.slotsUsed ≤ n →
    ∀ {c : T → K},
      (∀ (i : T), (G i).deg ≤ d) →
        (∃ v, D.live G c k v) →
          ∃ W,
            (∀ (b : D.S.E → Fin D.q), W b ≠ 0) ∧
              TensorFrontier.Quadratic ((2 * D.S.target + 1) * (d + 1) ^ 4)
                (TensorFrontier.Hom.source G c n) (TensorFrontier.State.tableSum D.S.G W)
```

320 local declarations including the result. External theorems [E076](DEPENDENCIES.md#e076)

<a id="theorem-hom.kit.narrow_live"></a>

### [`Hom.Kit.narrow_live`](../TensorFrontier/NarrowRegime.lean#L45)

```lean
∀ (D : TensorFrontier.Hom.Kit) {K T : Type} [inst : Field K] [inst_1 : Fintype T]
  {G : T → TensorFrontier.Hom.Pattern} [CharZero K] (c : T → K),
  (∀ (j : T), c j ≠ 0) →
    ∀ {i : T} {B b t : ℕ},
      TensorFrontier.Hom.Reduced G →
        D.S.Eligible (G i) B →
          (∀ (j : T), D.S.Eligible (G j) B → min (G j).l (G j).r ≤ b) →
            Fintype.card T * D.extra ^ b ≤ 2 ^ t →
              TensorFrontier.Moments.cost t 0 + (b + 1) ≤ D.extra →
                0 < D.ordinary → 0 < D.serial → ∃ k ≤ B, ∃ w, D.live G c k w
```

320 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.mesh.of_width"></a>

### [`Hom.Mesh.of_width`](../TensorFrontier/Mesh.lean#L55)

```lean
∀ {P : TensorFrontier.Hom.Pattern} {k : ℕ} {I : Type} [inst : Fintype I],
  0 < k →
    ¬P.Width TensorFrontier.Model.circuit (Fintype.card I * k + k) →
      ∃ C H, TensorFrontier.Hom.Mesh.Rich k C H
```

216 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.net.flow.flag_sum"></a>

### [`Hom.Net.Flow.flag_sum`](../TensorFrontier/Parity.lean#L71)

```lean
∀ {S : TensorFrontier.Hom.Net} {P : TensorFrontier.Hom.Pattern} {A : Type}
  [inst : AddCommMonoid A] (f : P.V → A) (r : P.V → S.Role) (a : S.Act P)
  (h : TensorFrontier.Hom.Net.Flow r a),
  (∀ (t : A), t + t = 0) →
    ∀ (e : S.E),
      ∑ i, TensorFrontier.Hom.Net.Flow.flagValue f a e i =
        f (h.hub (S.G.left e)) + f (h.hub (S.G.right e))
```

88 local declarations including the result. External theorems [E076](DEPENDENCIES.md#e076)

<a id="theorem-hom.net.flow.shadow"></a>

### [`Hom.Net.Flow.shadow`](../TensorFrontier/Shadow.lean#L69)

```lean
{S : TensorFrontier.Hom.Net} →
  {P : TensorFrontier.Hom.Pattern} →
    {r : P.V → S.Role} →
      {a : S.Act P} → TensorFrontier.Hom.Net.Flow r a → TensorFrontier.Hom.Shadow S.G P
```

110 local declarations including the result. External theorems [E076](DEPENDENCIES.md#e076)

<a id="theorem-hom.nocancellation.degree"></a>

### [`Hom.NoCancellation.degree`](../TensorFrontier/Positive.lean#L23)

```lean
∀ {F : Type} [inst : Field F] {T : Type} [inst_1 : Fintype T] {G : T → TensorFrontier.Hom.Pattern}
  {c : T → F} {n : ℕ},
  TensorFrontier.Hom.NoCancellation c →
    0 < n → ∀ (i : T), (G i).deg ≤ (TensorFrontier.Hom.source G c n).totalDegree
```

33 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.nocancellation.of_functional"></a>

### [`Hom.NoCancellation.of_functional`](../TensorFrontier/Recognition.lean#L16)

```lean
∀ {F : Type} [inst : Field F] {T : Type} [inst_1 : Fintype T] {c : T → F} (L : F →+ ℝ),
  (∀ (i : T), 0 < L (c i)) → TensorFrontier.Hom.NoCancellation c
```

2 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.outlook.literal"></a>

### [`Hom.Outlook.literal`](../TensorFrontier/Outlook.lean#L106)

```lean
∀ (F : Type) [inst : Field F] [CharZero F],
  ∃ P,
    P.Total ∧
      OAI.Computability.VPVNP.PolynomiallyBounded P.degree ∧
        (∀ (n : ℕ), P.count n = 1) ∧
          P.Easy TensorFrontier.Model.circuit ∧
            ∀ n ≥ 2,
              ∃ i,
                (P.G n i).l + (P.G n i).r = n ∧
                  (P.G n i).Width TensorFrontier.Model.circuit 1 ∧
                    ¬(P.G n i).Width TensorFrontier.Model.circuit 0
```

363 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E076](DEPENDENCIES.md#e076)

<a id="theorem-hom.pattern.logic.eval_width"></a>

### [`Hom.Pattern.Logic.eval_width`](../TensorFrontier/CountingPlan.lean#L74)

```lean
∀ {P : TensorFrontier.Hom.Pattern} {n k : ℕ} {X Y : TensorFrontier.Counting.Table n n}
  {m : TensorFrontier.Model} {F : Type} [inst : Field F] [inst_1 : CharZero F],
  P.Width m k →
    TensorFrontier.Counting.Indist (k + 1) X Y →
      (TensorFrontier.Hom.Pattern.Logic.read F X) (P.polynomial F n) =
        (TensorFrontier.Hom.Pattern.Logic.read F Y) (P.polynomial F n)
```

182 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.pattern.plan.width"></a>

### [`Hom.Pattern.Plan.width`](../TensorFrontier/ZoneConversion.lean#L106)

```lean
∀ {P : TensorFrontier.Hom.Pattern} {k : ℕ} {m : TensorFrontier.Model},
  P.Plan m k Finset.univ → P.Width m k
```

94 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.biclique.counterexample"></a>

### [`Hom.Rectangular.Biclique.counterexample`](../TensorFrontier/RectSchedule.lean#L77)

```lean
∀ (F : Type) [inst : Field F] [inst_1 : CharZero F],
  have P := TensorFrontier.Hom.Rectangular.Biclique.test Prod.fst Prod.snd F;
  TensorFrontier.Hom.Rectangular.SmallRigid P ∧
    TensorFrontier.Hom.Rectangular.SmallOrbits P ∧ ¬TensorFrontier.Hom.Rectangular.Bounded P
```

750 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.biclique.deletion"></a>

### [`Hom.Rectangular.Biclique.deletion`](../TensorFrontier/RectBiclique.lean#L63)

```lean
∀ {n m t b : ℕ},
  2 * t ≤ n →
    2 * t ≤ m →
      (TensorFrontier.Hom.Inj.Saturated.Thin (TensorFrontier.Hom.Rectangular.Biclique.block n m t)
          b ↔
        t ≤ b)
```

16 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.biclique.obstruction"></a>

### [`Hom.Rectangular.Biclique.obstruction`](../TensorFrontier/RectPresentations.lean#L61)

```lean
∀ {I : Type} {n m : I → ℕ},
  ¬TensorFrontier.Hom.Rectangular.Comparable n m →
    ∀ (F : Type) [inst : Field F] [inst_1 : CharZero F],
      have P := TensorFrontier.Hom.Rectangular.Biclique.test n m F;
      TensorFrontier.Hom.Rectangular.SmallRigid P ∧
        TensorFrontier.Hom.Rectangular.SmallOrbits P ∧
          ¬TensorFrontier.Hom.Rectangular.Bounded P ∧
            ∀ (M : TensorFrontier.Model), ¬TensorFrontier.Hom.Rectangular.Representable M P
```

909 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.onepattern.all_pairs"></a>

### [`Hom.Rectangular.OnePattern.all_pairs`](../TensorFrontier/SingleImplications.lean#L53)

```lean
have n := Prod.fst;
have m := Prod.snd;
have P := TensorFrontier.Hom.Rectangular.OnePattern.exampleFamily n m ℚ;
(∀ (i : ℕ × ℕ),
    P i =
      TensorFrontier.Hom.Rectangular.hom
        (TensorFrontier.Hom.Rectangular.OnePattern.complete
          (TensorFrontier.Hom.Rectangular.OnePattern.size (n i) (m i)))
        ℚ (n i) (m i)) ∧
  TensorFrontier.Hom.Rectangular.SmallRigid P ∧
    TensorFrontier.Hom.Rectangular.SmallOrbits P ∧
      ¬TensorFrontier.Hom.Rectangular.OnePattern.SimpleBounded P ∧
        ¬TensorFrontier.Hom.Rectangular.Bounded P ∧
          ¬TensorFrontier.Hom.Rectangular.OnePattern.BooleanSpan TensorFrontier.Model.circuit P ∧
            ¬TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P ∧
              ¬TensorFrontier.Hom.Rectangular.Separate P ∧
                ¬∃ k,
                    ∀ (i : ℕ × ℕ),
                      (TensorFrontier.Hom.Rectangular.OnePattern.complete
                            (TensorFrontier.Hom.Rectangular.OnePattern.size (n i) (m i))).Width
                        TensorFrontier.Model.circuit k
```

887 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.onepattern.cheap"></a>

### [`Hom.Rectangular.OnePattern.cheap`](../TensorFrontier/SingleRectangles.lean#L46)

```lean
∀ {I : Type} (n m : I → ℕ) (F : Type) [inst : Field F],
  TensorFrontier.Hom.Rectangular.SmallRigid
    (TensorFrontier.Hom.Rectangular.OnePattern.exampleFamily n m F)
```

164 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.onepattern.criterion"></a>

### [`Hom.Rectangular.OnePattern.criterion`](../TensorFrontier/SingleRectangles.lean#L76)

```lean
∀ {I : Type} (n m : I → ℕ) (F : Type) [inst : Field F] [inst_1 : CharZero F],
  ((∀ (P : TensorFrontier.Hom.Rectangular.Family n m),
        TensorFrontier.Hom.Rectangular.SmallOrbits P →
          TensorFrontier.Hom.Rectangular.OnePattern.SimpleBounded P) ↔
      TensorFrontier.Hom.Rectangular.Comparable n m) ∧
    ((∀ (P : TensorFrontier.Hom.Rectangular.Family n m),
        TensorFrontier.Hom.Rectangular.SmallRigid P →
          TensorFrontier.Hom.Rectangular.OnePattern.SimpleBounded P) ↔
      TensorFrontier.Hom.Rectangular.Comparable n m)
```

500 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.onepattern.lower"></a>

### [`Hom.Rectangular.OnePattern.lower`](../TensorFrontier/SingleLower.lean#L46)

```lean
∀ {k d n m : ℕ},
  d + 1 < k →
    k * 2 ^ k ≤ n →
      k * 2 ^ k ≤ m →
        ¬TensorFrontier.Hom.Rectangular.OnePattern.SimpleWidth d fun X =>
            (TensorFrontier.Hom.Rectangular.OnePattern.complete k).hom X
```

139 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.onepattern.necessary"></a>

### [`Hom.Rectangular.OnePattern.necessary`](../TensorFrontier/SingleRectangles.lean#L58)

```lean
∀ {I F : Type} [inst : Field F] {n m : I → ℕ} [inst_1 : CharZero F],
  TensorFrontier.Hom.Rectangular.OnePattern.SimpleBounded
      (TensorFrontier.Hom.Rectangular.OnePattern.exampleFamily n m F) →
    TensorFrontier.Hom.Rectangular.Comparable n m
```

156 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.onepattern.single"></a>

### [`Hom.Rectangular.OnePattern.single`](../TensorFrontier/SingleImplications.lean#L35)

```lean
∀ {I : Type} {n m : I → ℕ},
  ¬TensorFrontier.Hom.Rectangular.Comparable n m →
    ∀ (F : Type) [inst : Field F] [inst_1 : CharZero F],
      have P := TensorFrontier.Hom.Rectangular.OnePattern.exampleFamily n m F;
      TensorFrontier.Hom.Rectangular.SmallRigid P ∧
        TensorFrontier.Hom.Rectangular.SmallOrbits P ∧
          ¬TensorFrontier.Hom.Rectangular.OnePattern.SimpleBounded P ∧
            ¬TensorFrontier.Hom.Rectangular.Bounded P ∧
              (∀ (M : TensorFrontier.Model),
                  ¬TensorFrontier.Hom.Rectangular.OnePattern.BooleanSpan M P) ∧
                (∀ (M : TensorFrontier.Model),
                    ¬TensorFrontier.Hom.Rectangular.Representable M P) ∧
                  ¬TensorFrontier.Hom.Rectangular.Separate P ∧
                    ¬∃ k,
                        ∀ (i : I),
                          (TensorFrontier.Hom.Rectangular.OnePattern.complete
                                (TensorFrontier.Hom.Rectangular.OnePattern.size (n i)
                                  (m i))).Width
                            TensorFrontier.Model.circuit k
```

880 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.onepattern.upper"></a>

### [`Hom.Rectangular.OnePattern.upper`](../TensorFrontier/SingleUpper.lean#L63)

```lean
∀ {k n m : ℕ} (F : Type) [inst : Field F],
  k ≤ min n m →
    min n m ^ k ≤ n + m + 1 →
      ∃ D,
        D.val D.root = TensorFrontier.Hom.Rectangular.OnePattern.polynomial k n m F ∧
          D.Rigid ∧
            D.size ≤
              TensorFrontier.Hom.Rectangular.OnePattern.expense (n + m) +
                TensorFrontier.Hom.Rectangular.OnePattern.expense (n + m) *
                  TensorFrontier.Hom.Rectangular.OnePattern.expense (n + m)
```

142 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.padding.matching"></a>

### [`Hom.Rectangular.Padding.matching`](../TensorFrontier/RectSubgraphs.lean#L89)

```lean
∀ {F : Type} [inst : Field F] {I : Type} [inst_1 : CharZero F]
  (P : TensorFrontier.Hom.Inj.Family I) (c : I → F),
  (∀ (i : I), c i ≠ 0) →
    P.Growing →
      TensorFrontier.Hom.Rectangular.Comparable P.n P.m →
        (TensorFrontier.Hom.Rectangular.Bounded
              (TensorFrontier.Hom.Rectangular.Padding.subgraphs P c) ↔
            P.Bounded) ∧
          (TensorFrontier.Hom.Rectangular.SmallOrbits
                (TensorFrontier.Hom.Rectangular.Padding.subgraphs P c) ↔
              P.Bounded) ∧
            (TensorFrontier.Hom.Rectangular.SmallRigid
                (TensorFrontier.Hom.Rectangular.Padding.subgraphs P c) ↔
              P.Bounded)
```

839 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.padding.normalize"></a>

### [`Hom.Rectangular.Padding.normalize`](../TensorFrontier/RectNormalize.lean#L69)

```lean
∀ {X Y R : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : CommSemiring R]
  {G : TensorFrontier.Hom.Pattern},
  TensorFrontier.Hom.Inj.Simple G →
    ∀ (x : G.L ↪ X) (y : G.R ↪ Y) (Z : X → Y → R),
      TensorFrontier.Hom.Inj.Saturated.orbit (TensorFrontier.Hom.Rectangular.Padding.matrix G x y)
          (Function.uncurry Z) =
        ↑(TensorFrontier.Hom.Rectangular.Padding.repeatCount x) *
            ↑(TensorFrontier.Hom.Rectangular.Padding.repeatCount y) *
          TensorFrontier.Hom.Inj.evaluate G Z
```

32 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.representable.circuits"></a>

### [`Hom.Rectangular.Representable.circuits`](../TensorFrontier/RectRepair.lean#L42)

```lean
∀ {I F : Type} [inst : Field F] {n m : I → ℕ} {P : TensorFrontier.Hom.Rectangular.Family n m}
  [CharZero F],
  TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P →
    TensorFrontier.Hom.Rectangular.SeparateRigid P ∧ TensorFrontier.Hom.Rectangular.RigidOrbits P
```

546 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.representable.width"></a>

### [`Hom.Rectangular.Representable.width`](../TensorFrontier/RectPresentations.lean#L56)

```lean
∀ {I F : Type} [inst : Field F] {M : TensorFrontier.Model} [inst_1 : CharZero F] {n m : I → ℕ}
  {P : TensorFrontier.Hom.Rectangular.Family n m},
  TensorFrontier.Hom.Rectangular.Representable M P → TensorFrontier.Hom.Rectangular.Bounded P
```

218 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.restriction.upper"></a>

### [`Hom.Rectangular.Restriction.upper`](../TensorFrontier/RectConstruction.lean#L25)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (k : ℕ),
  ∃ b,
    ∀ (n m : ℕ) (P : TensorFrontier.Hom.Rectangular.Poly F (Fin n) (Fin m)),
      TensorFrontier.Hom.Rectangular.Span TensorFrontier.Model.circuit k P →
        ∃ D,
          D.val D.root = P ∧
            D.Rigid ∧ D.Sides ((n + 1) ^ b) ((m + 1) ^ b) ∧ D.Orbits ((n + m + 1) ^ b)
```

532 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.separate.span"></a>

### [`Hom.Rectangular.Separate.span`](../TensorFrontier/RectSimulate.lean#L93)

```lean
∀ {I F : Type} [inst : Field F] [CharZero F] {n m : I → ℕ}
  {P : TensorFrontier.Hom.Rectangular.Family n m},
  TensorFrontier.Hom.Rectangular.Separate P →
    TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P
```

532 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.smallorbits.span"></a>

### [`Hom.Rectangular.SmallOrbits.span`](../TensorFrontier/RectSimulate.lean#L101)

```lean
∀ {I F : Type} [inst : Field F] [CharZero F] {n m : I → ℕ}
  {P : TensorFrontier.Hom.Rectangular.Family n m},
  TensorFrontier.Hom.Rectangular.SmallOrbits P →
    TensorFrontier.Hom.Rectangular.Comparable n m →
      TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P
```

543 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.smallorbits.width"></a>

### [`Hom.Rectangular.SmallOrbits.width`](../TensorFrontier/RectWidth.lean#L101)

```lean
∀ {I F : Type} [inst : Field F] {n m : I → ℕ} {P : TensorFrontier.Hom.Rectangular.Family n m}
  [inst_1 : CharZero F],
  TensorFrontier.Hom.Rectangular.SmallOrbits P →
    TensorFrontier.Hom.Rectangular.Comparable n m → TensorFrontier.Hom.Rectangular.Bounded P
```

260 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.square.hom"></a>

### [`Hom.Rectangular.Square.hom`](../TensorFrontier/RectSquareHom.lean#L34)

```lean
∀ {n m : ℕ} (G : TensorFrontier.Hom.Pattern) (X : TensorFrontier.Counting.Table n m),
  G.hom (TensorFrontier.Hom.Rectangular.Square.square X) = G.hom X
```

26 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.square.preserve"></a>

### [`Hom.Rectangular.Square.preserve`](../TensorFrontier/RectSquareLogic.lean#L66)

```lean
∀ {n m d : ℕ} {X Y : TensorFrontier.Counting.Table n m},
  TensorFrontier.Counting.Indist d X Y →
    TensorFrontier.Counting.Indist d (TensorFrontier.Hom.Rectangular.Square.square X)
      (TensorFrontier.Hom.Rectangular.Square.square Y)
```

61 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.classification"></a>

### [`Hom.Rectangular.classification`](../TensorFrontier/RectClassification.lean#L45)

```lean
∀ {I F : Type} [inst : Field F] [inst_1 : CharZero F]
  {P : TensorFrontier.Hom.Inj.Saturated.Series I} {c : I → F},
  (∀ (i : I), c i ≠ 0) →
    P.FewTypes →
      TensorFrontier.Hom.Rectangular.Comparable P.n P.m →
        (TensorFrontier.Hom.Rectangular.Bounded (P.poly c) ↔ P.Deletions) ∧
          (TensorFrontier.Hom.Rectangular.SmallOrbits (P.poly c) ↔ P.Deletions) ∧
            (TensorFrontier.Hom.Rectangular.SmallRigid (P.poly c) ↔ P.Deletions)
```

877 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.criterion"></a>

### [`Hom.Rectangular.criterion`](../TensorFrontier/RectSchedule.lean#L84)

```lean
∀ {I : Type} (n m : I → ℕ) (F : Type) [inst : Field F] [inst_1 : CharZero F],
  ((∀ (P : TensorFrontier.Hom.Rectangular.Family n m),
        TensorFrontier.Hom.Rectangular.SmallOrbits P → TensorFrontier.Hom.Rectangular.Bounded P) ↔
      TensorFrontier.Hom.Rectangular.Comparable n m) ∧
    ((∀ (P : TensorFrontier.Hom.Rectangular.Family n m),
        TensorFrontier.Hom.Rectangular.SmallRigid P → TensorFrontier.Hom.Rectangular.Bounded P) ↔
      TensorFrontier.Hom.Rectangular.Comparable n m)
```

910 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.orbit_iff"></a>

### [`Hom.Rectangular.orbit_iff`](../TensorFrontier/RectRepair.lean#L59)

```lean
∀ {I F : Type} [inst : Field F] {n m : I → ℕ} [CharZero F],
  TensorFrontier.Hom.Rectangular.Comparable n m →
    ∀ (P : TensorFrontier.Hom.Rectangular.Family n m),
      (TensorFrontier.Hom.Rectangular.SmallOrbits P ↔
          TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P) ∧
        (TensorFrontier.Hom.Rectangular.RigidOrbits P ↔
          TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P)
```

907 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.presentation_criterion"></a>

### [`Hom.Rectangular.presentation_criterion`](../TensorFrontier/RectRepair.lean#L66)

```lean
∀ {I : Type} (n m : I → ℕ) (F : Type) [inst : Field F] [CharZero F],
  ((∀ (P : TensorFrontier.Hom.Rectangular.Family n m),
        TensorFrontier.Hom.Rectangular.SmallOrbits P ↔
          TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P) ↔
      TensorFrontier.Hom.Rectangular.Comparable n m) ∧
    ((∀ (P : TensorFrontier.Hom.Rectangular.Family n m),
        TensorFrontier.Hom.Rectangular.RigidOrbits P ↔
          TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P) ↔
      TensorFrontier.Hom.Rectangular.Comparable n m)
```

1541 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.separate_iff"></a>

### [`Hom.Rectangular.separate_iff`](../TensorFrontier/RectRepair.lean#L53)

```lean
∀ {I F : Type} [inst : Field F] {n m : I → ℕ} [CharZero F]
  (P : TensorFrontier.Hom.Rectangular.Family n m),
  (TensorFrontier.Hom.Rectangular.Separate P ↔
      TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P) ∧
    (TensorFrontier.Hom.Rectangular.SeparateRigid P ↔
      TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P)
```

897 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.rectangular.thin_symmetric"></a>

### [`Hom.Rectangular.thin_symmetric`](../TensorFrontier/RectFeasible.lean#L76)

```lean
∀ {I F : Type} [inst : Field F] [Infinite F] {P : TensorFrontier.Hom.Inj.Saturated.Series I},
  P.Deletions → ∀ (c : I → F), TensorFrontier.Hom.Rectangular.SmallRigid (P.poly c)
```

272 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.rectangular.unrestricted"></a>

### [`Hom.Rectangular.unrestricted`](../TensorFrontier/RectPresentations.lean#L69)

```lean
have P := TensorFrontier.Hom.Rectangular.Biclique.test Prod.fst Prod.snd ℚ;
TensorFrontier.Hom.Rectangular.SmallRigid P ∧
  TensorFrontier.Hom.Rectangular.SmallOrbits P ∧
    ¬TensorFrontier.Hom.Rectangular.Bounded P ∧
      ¬TensorFrontier.Hom.Rectangular.Representable TensorFrontier.Model.circuit P
```

916 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.shadow.grid"></a>

### [`Hom.Shadow.grid`](../TensorFrontier/ShadowCuts.lean#L66)

```lean
∀ {P : TensorFrontier.Hom.Pattern} {k n : ℕ}
  (H : TensorFrontier.Hom.Shadow (TensorFrontier.Split.graph n) P),
  9 * (k + 1) < n → ¬P.Width TensorFrontier.Model.circuit k
```

138 local declarations including the result. External theorems [E047](DEPENDENCIES.md#e047) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083)

<a id="theorem-hom.shadow.interval"></a>

### [`Hom.Shadow.interval`](../TensorFrontier/ShadowPath.lean#L57)

```lean
∀ {d : ℕ} {P : TensorFrontier.Hom.Pattern} {k : ℕ} {U : Finset P.V} {l t : ℕ}
  {H : TensorFrontier.Hom.Shadow (OAI.Hierarchy.IncidenceGraph.path d) P},
  P.Plan TensorFrontier.Model.formula k U → t ≤ d → H.Clear U l t → t - l < 2 ^ k
```

60 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.shadow.tree"></a>

### [`Hom.Shadow.tree`](../TensorFrontier/ShadowCuts.lean#L83)

```lean
∀ {P : TensorFrontier.Hom.Pattern} {k : ℕ}
  (H : TensorFrontier.Hom.Shadow (OAI.Hierarchy.BinaryTree.graph (2 * (3 * (k + 1)) + 1)) P),
  ¬P.Width TensorFrontier.Model.abp k
```

115 local declarations including the result. External theorems [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E083](DEPENDENCIES.md#e083)

<a id="theorem-hom.signed.conditions"></a>

### [`Hom.Signed.Conditions`](../TensorFrontier/Recognition.lean#L36)

```lean
{F : Type} → [inst : Field F] → TensorFrontier.Hom.Signed F → Prop
```

23 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.signed.tests"></a>

### [`Hom.Signed.Tests`](../TensorFrontier/Recognition.lean#L43)

```lean
{F : Type} → [inst : Field F] → TensorFrontier.Hom.Signed F → TensorFrontier.Model → Prop
```

92 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.signed.any_representation"></a>

### [`Hom.Signed.any_representation`](../TensorFrontier/Representations.lean#L42)

```lean
∀ {F : Type} [inst : Field F] {m : TensorFrontier.Model} {P : TensorFrontier.Hom.Signed F}
  {a L : ℕ} [CharZero F],
  0 < a →
    1 ≤ L →
      ∀ {R : ℕ},
        (∀ n ≥ R, P.Regime a L n) →
          P.Fits → TensorFrontier.Hom.Representable m P.poly → P.Bounded m
```

1604 local declarations including the result. External theorems [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.classification"></a>

### [`Hom.Signed.classification`](../TensorFrontier/Classification.lean#L68)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} {m : TensorFrontier.Model}
  [CharZero F],
  TensorFrontier.State.EuclideanInput F →
    TensorFrontier.Hom.Exclusion m →
      P.Total →
        OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
          OAI.Computability.VPVNP.PolynomiallyBounded P.count → P.Classification m
```

1262 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-hom.signed.classification_of_flats"></a>

### [`Hom.Signed.classification_of_flats`](../TensorFrontier/FlatInput.lean#L27)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F},
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model),
      P.Total →
        OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
          OAI.Computability.VPVNP.PolynomiallyBounded P.count → P.Classification m
```

1885 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.classification_slack"></a>

### [`Hom.Signed.classification_slack`](../TensorFrontier/Classification.lean#L76)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} {m : TensorFrontier.Model} {δ : ℝ}
  [CharZero F],
  TensorFrontier.State.EuclideanInput F →
    TensorFrontier.Hom.Exclusion m →
      0 < δ →
        (∀ (n : ℕ) (i : P.T n), ↑(max (P.G n i).l (P.G n i).r) ≤ (1 - δ) * ↑n) →
          OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
            OAI.Computability.VPVNP.PolynomiallyBounded P.count → P.Classification m
```

1255 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-hom.signed.component_classification"></a>

### [`Hom.Signed.component_classification`](../TensorFrontier/Single.lean#L40)

```lean
∀ {F : Type} [inst : Field F] (P : TensorFrontier.Hom.Signed F) [CharZero F],
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model),
      P.Total →
        OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
          OAI.Computability.VPVNP.PolynomiallyBounded P.count → (P.ComponentsEasy m ↔ P.Bounded m)
```

1905 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E009](DEPENDENCIES.md#e009) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.components"></a>

### [`Hom.Signed.components`](../TensorFrontier/Single.lean#L32)

```lean
∀ {F : Type} [inst : Field F] {m : TensorFrontier.Model} (P : TensorFrontier.Hom.Signed F),
  OAI.Computability.VPVNP.PolynomiallyBounded P.degree → (P.ComponentsEasy m ↔ P.BorderEasy m)
```

173 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E009](DEPENDENCIES.md#e009) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060)

<a id="theorem-hom.signed.necessity"></a>

### [`Hom.Signed.necessity`](../TensorFrontier/Necessity.lean#L36)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} {m : TensorFrontier.Model}
  {a L : ℕ} [CharZero F],
  TensorFrontier.State.EuclideanInput F →
    TensorFrontier.Hom.Exclusion m →
      0 < a →
        1 ≤ L →
          ∀ {R : ℕ},
            (∀ n ≥ R, P.Regime a L n) →
              P.Fits →
                OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
                  P.BorderEasy m → P.Bounded m
```

1140 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E093](DEPENDENCIES.md#e093) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-hom.signed.no_vp"></a>

### [`Hom.Signed.no_VP`](../TensorFrontier/Classification.lean#L87)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} [CharZero F],
  TensorFrontier.State.EuclideanInput F →
    TensorFrontier.Hom.GridTheorem →
      P.Total →
        OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
          OAI.Computability.VPVNP.PolynomiallyBounded P.count →
            ¬P.Bounded TensorFrontier.Model.circuit →
              ¬P.Easy TensorFrontier.Model.circuit ∧ ¬P.BorderEasy TensorFrontier.Model.circuit
```

1263 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-hom.signed.pathwidth"></a>

### [`Hom.Signed.pathwidth`](../TensorFrontier/FlatInput.lean#L42)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F},
  TensorFrontier.Flats F →
    P.Total →
      OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
        OAI.Computability.VPVNP.PolynomiallyBounded P.count →
          P.Classification TensorFrontier.Model.abp
```

1558 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.positive_classification"></a>

### [`Hom.Signed.positive_classification`](../TensorFrontier/PositiveWidth.lean#L87)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} [CharZero F],
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model),
      (∀ (n : ℕ), TensorFrontier.Hom.NoCancellation (P.c n)) →
        OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
          OAI.Computability.VPVNP.PolynomiallyBounded P.count → P.Classification m
```

1632 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.positive_lower"></a>

### [`Hom.Signed.positive_lower`](../TensorFrontier/PositiveWidth.lean#L63)

```lean
∀ {F : Type} [inst : Field F] {m : TensorFrontier.Model} {P : TensorFrontier.Hom.Signed F}
  [CharZero F],
  TensorFrontier.State.EuclideanInput F →
    (∀ (n : ℕ), TensorFrontier.Hom.NoCancellation (P.c n)) →
      OAI.Computability.VPVNP.PolynomiallyBounded P.degree → P.BorderEasy m → P.Bounded m
```

1460 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E093](DEPENDENCIES.md#e093) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-hom.signed.recognition"></a>

### [`Hom.Signed.recognition`](../TensorFrontier/Recognition.lean#L52)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F},
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model),
      P.Conditions →
        OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
          OAI.Computability.VPVNP.PolynomiallyBounded P.count → P.Tests m
```

2564 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E009](DEPENDENCIES.md#e009) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.representation"></a>

### [`Hom.Signed.representation`](../TensorFrontier/Representations.lean#L60)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} [CharZero F]
  (m : TensorFrontier.Model),
  P.Total → P.WideLists → (TensorFrontier.Hom.Representable m P.poly ↔ P.Bounded m)
```

1611 local declarations including the result. External theorems [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.representation_positive"></a>

### [`Hom.Signed.representation_positive`](../TensorFrontier/Representations.lean#L71)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} [CharZero F]
  (m : TensorFrontier.Model),
  (∀ (n : ℕ), TensorFrontier.Hom.NoCancellation (P.c n)) →
    (TensorFrontier.Hom.Representable m P.poly ↔ P.Bounded m)
```

1358 local declarations including the result. External theorems [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.representation_slack"></a>

### [`Hom.Signed.representation_slack`](../TensorFrontier/Representations.lean#L66)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} {a : ℕ} [CharZero F]
  (m : TensorFrontier.Model),
  0 < a → P.Margin a → (TensorFrontier.Hom.Representable m P.poly ↔ P.Bounded m)
```

1608 local declarations including the result. External theorems [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.rigid"></a>

### [`Hom.Signed.rigid`](../TensorFrontier/RigidSymmetry.lean#L80)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} [CharZero F]
  (m : TensorFrontier.Model),
  P.Total → P.WideLists → (TensorFrontier.Hom.Sym.RigidSymmetric m P.poly ↔ P.Bounded m)
```

2211 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.rigid_ordinary"></a>

### [`Hom.Signed.rigid_ordinary`](../TensorFrontier/RigidSymmetry.lean#L96)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} [CharZero F],
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model),
      P.Total →
        OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
          OAI.Computability.VPVNP.PolynomiallyBounded P.count →
            (TensorFrontier.Hom.Sym.RigidSymmetric m P.poly ↔ P.Easy m) ∧
              (TensorFrontier.Hom.Sym.RigidSymmetric m P.poly ↔ P.BorderEasy m)
```

2507 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.rigid_positive"></a>

### [`Hom.Signed.rigid_positive`](../TensorFrontier/RigidSymmetry.lean#L88)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} [CharZero F]
  (m : TensorFrontier.Model),
  (∀ (n : ℕ), TensorFrontier.Hom.NoCancellation (P.c n)) →
    (TensorFrontier.Hom.Sym.RigidSymmetric m P.poly ↔ P.Bounded m)
```

1958 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.rigid_slack"></a>

### [`Hom.Signed.rigid_slack`](../TensorFrontier/RigidSymmetry.lean#L84)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} [CharZero F]
  (m : TensorFrontier.Model) {a : ℕ},
  0 < a → P.Margin a → (TensorFrontier.Hom.Sym.RigidSymmetric m P.poly ↔ P.Bounded m)
```

2208 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.subexponential_lower"></a>

### [`Hom.Signed.subexponential_lower`](../TensorFrontier/Classification.lean#L52)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} {m : TensorFrontier.Model} {δ : ℝ}
  [CharZero F],
  TensorFrontier.State.EuclideanInput F →
    TensorFrontier.Hom.Exclusion m →
      P.Total →
        0 < δ →
          δ < 1 / 2 →
            (∀ᶠ (n : ℕ) in Filter.atTop, ↑(P.count n) ≤ Real.exp (↑n ^ (1 / 2 - δ))) →
              OAI.Computability.VPVNP.PolynomiallyBounded P.degree → P.BorderEasy m → P.Bounded m
```

1150 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E093](DEPENDENCIES.md#e093) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-hom.signed.symmetric"></a>

### [`Hom.Signed.symmetric`](../TensorFrontier/SymmetricResults.lean#L21)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F}
  (m : TensorFrontier.Model),
  P.Total → P.WideLists → (TensorFrontier.Hom.Sym.Symmetric m P.poly ↔ P.Bounded m)
```

2146 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.symmetric_ordinary"></a>

### [`Hom.Signed.symmetric_ordinary`](../TensorFrontier/SymmetricResults.lean#L39)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F},
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model),
      P.Total →
        OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
          OAI.Computability.VPVNP.PolynomiallyBounded P.count →
            (TensorFrontier.Hom.Sym.Symmetric m P.poly ↔ P.Easy m) ∧
              (TensorFrontier.Hom.Sym.Symmetric m P.poly ↔ P.BorderEasy m)
```

2442 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.symmetric_positive"></a>

### [`Hom.Signed.symmetric_positive`](../TensorFrontier/SymmetricResults.lean#L29)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F}
  (m : TensorFrontier.Model),
  (∀ (n : ℕ), TensorFrontier.Hom.NoCancellation (P.c n)) →
    (TensorFrontier.Hom.Sym.Symmetric m P.poly ↔ P.Bounded m)
```

1893 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.symmetric_slack"></a>

### [`Hom.Signed.symmetric_slack`](../TensorFrontier/SymmetricResults.lean#L25)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F}
  (m : TensorFrontier.Model) {a : ℕ},
  0 < a → P.Margin a → (TensorFrontier.Hom.Sym.Symmetric m P.poly ↔ P.Bounded m)
```

2143 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.signed.treedepth"></a>

### [`Hom.Signed.treedepth`](../TensorFrontier/FlatInput.lean#L47)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F},
  TensorFrontier.Flats F →
    P.Total →
      OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
        OAI.Computability.VPVNP.PolynomiallyBounded P.count →
          P.Classification TensorFrontier.Model.formula
```

1320 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.treewidth"></a>

### [`Hom.Signed.treewidth`](../TensorFrontier/FlatInput.lean#L37)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F},
  TensorFrontier.Flats F →
    P.Total →
      OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
        OAI.Computability.VPVNP.PolynomiallyBounded P.count →
          P.Classification TensorFrontier.Model.circuit
```

1782 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.unbounded_treewidth"></a>

### [`Hom.Signed.unbounded_treewidth`](../TensorFrontier/FlatInput.lean#L32)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F},
  TensorFrontier.Flats F →
    P.Total →
      OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
        OAI.Computability.VPVNP.PolynomiallyBounded P.count →
          ¬P.Bounded TensorFrontier.Model.circuit →
            ¬P.Easy TensorFrontier.Model.circuit ∧ ¬P.BorderEasy TensorFrontier.Model.circuit
```

1783 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.signed.unlimited_lower"></a>

### [`Hom.Signed.unlimited_lower`](../TensorFrontier/Classification.lean#L59)

```lean
∀ {F : Type} [inst : Field F] {P : TensorFrontier.Hom.Signed F} {m : TensorFrontier.Model} {δ : ℝ}
  [CharZero F],
  TensorFrontier.State.EuclideanInput F →
    TensorFrontier.Hom.Exclusion m →
      0 < δ →
        (∀ (n : ℕ) (i : P.T n), ↑(max (P.G n i).l (P.G n i).r) ≤ (1 - δ) * ↑n) →
          OAI.Computability.VPVNP.PolynomiallyBounded P.degree → P.BorderEasy m → P.Bounded m
```

1145 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E093](DEPENDENCIES.md#e093) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-hom.single.classification"></a>

### [`Hom.Single.classification`](../TensorFrontier/Single.lean#L109)

```lean
∀ {F : Type} [inst : Field F] {P : ℕ → TensorFrontier.Hom.Pattern} [CharZero F],
  TensorFrontier.Flats F →
    ∀ (m : TensorFrontier.Model),
      (OAI.Computability.VPVNP.PolynomiallyBounded fun n => (P n).deg) →
        (TensorFrontier.Hom.Single.Exact F P m ↔ TensorFrontier.Hom.Single.Bounded P m) ∧
          (TensorFrontier.Hom.Single.Border F P m ↔ TensorFrontier.Hom.Single.Bounded P m)
```

1657 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.single.representation"></a>

### [`Hom.Single.representation`](../TensorFrontier/Representations.lean#L90)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (P : ℕ → TensorFrontier.Hom.Pattern)
  (m : TensorFrontier.Model),
  (TensorFrontier.Hom.Representable m fun n => (P n).polynomial F n) ↔
    TensorFrontier.Hom.Single.Bounded P m
```

1365 local declarations including the result. External theorems [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.single.rigid"></a>

### [`Hom.Single.rigid`](../TensorFrontier/RigidSymmetry.lean#L92)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (P : ℕ → TensorFrontier.Hom.Pattern)
  (m : TensorFrontier.Model),
  (TensorFrontier.Hom.Sym.RigidSymmetric m fun n => (P n).polynomial F n) ↔
    TensorFrontier.Hom.Single.Bounded P m
```

1965 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.single.symmetric"></a>

### [`Hom.Single.symmetric`](../TensorFrontier/SymmetricResults.lean#L35)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (P : ℕ → TensorFrontier.Hom.Pattern)
  (m : TensorFrontier.Model),
  (TensorFrontier.Hom.Sym.Symmetric m fun n => (P n).polynomial F n) ↔
    TensorFrontier.Hom.Single.Bounded P m
```

1900 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.single.symmetry"></a>

### [`Hom.Single.symmetry`](../TensorFrontier/Outlook.lean#L19)

```lean
∀ {F : Type} [inst : Field F] [CharZero F],
  TensorFrontier.Flats F →
    ∀ (P : ℕ → TensorFrontier.Hom.Pattern) (m : TensorFrontier.Model),
      (OAI.Computability.VPVNP.PolynomiallyBounded fun n => (P n).deg) →
        ((TensorFrontier.Hom.Sym.RigidSymmetric m fun n => (P n).polynomial F n) ↔
            TensorFrontier.Hom.Single.Exact F P m) ∧
          ((TensorFrontier.Hom.Sym.RigidSymmetric m fun n => (P n).polynomial F n) ↔
            TensorFrontier.Hom.Single.Border F P m)
```

2276 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-hom.sweep.excluded"></a>

### [`Hom.Sweep.excluded`](../TensorFrontier/Forest.lean#L75)

```lean
∀ {P : TensorFrontier.Hom.Pattern} {w : ℕ} {V : Type} {E : V → V → Prop} [inst : Fintype V]
  (tree : TensorFrontier.Hom.Sweep.Rooted E),
  ¬P.Width TensorFrontier.Model.abp w →
    Fintype.card V ≤ w + 2 → Nonempty (TensorFrontier.Hom.Minor P E)
```

286 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.action.support_bound"></a>

### [`Hom.Sym.Action.support_bound`](../TensorFrontier/OrbitGrowth.lean#L105)

```lean
∀ (b c : ℕ),
  ∃ N,
    ∀ n ≥ N,
      ∀ {α : Type} (A : TensorFrontier.Hom.Sym.Action n α) (x : α),
        A.Distinguishable c x → (A.orbit ∅ x).card ≤ n ^ b → (A.names x).card ≤ 2 * b
```

70 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.dag.trace.bound"></a>

### [`Hom.Sym.DAG.Trace.bound`](../TensorFrontier/GateNames.lean#L109)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] {b : ℕ} {D : TensorFrontier.Hom.Sym.DAG F n} {g : D.G}
  {L : List (TensorFrontier.Hom.Sym.Data F n)},
  D.Trace g L →
    TensorFrontier.Hom.Sym.Room b n →
      D.SmallOrbits (n ^ b) → (TensorFrontier.Hom.Sym.DAG.labels L).card ≤ 2 * b
```

96 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.dag.data_small"></a>

### [`Hom.Sym.DAG.data_small`](../TensorFrontier/GateNames.lean#L57)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] {b : ℕ} {D : TensorFrontier.Hom.Sym.DAG F n},
  TensorFrontier.Hom.Sym.Room b n →
    D.SmallOrbits (n ^ b) →
      ∀ (g : D.G), (TensorFrontier.Hom.Sym.act F n).Small (TensorFrontier.Hom.Sym.K b) (D.data g)
```

84 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.dag.expanded"></a>

### [`Hom.Sym.DAG.expanded`](../TensorFrontier/CircuitExpansion.lean#L106)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] {m : TensorFrontier.Model} {b : ℕ} [CharZero F]
  {D : TensorFrontier.Hom.Sym.DAG F n},
  TensorFrontier.Hom.Sym.Room b n →
    D.SmallOrbits (n ^ b) →
      D.Kind m →
        TensorFrontier.Hom.Sym.Described m
          (TensorFrontier.Hom.Sym.K b + TensorFrontier.Hom.Sym.K b) ∅ (D.val D.root)
```

225 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.dag.unique"></a>

### [`Hom.Sym.DAG.unique`](../TensorFrontier/Rigid.lean#L30)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] (D : TensorFrontier.Hom.Sym.DAG F n),
  D.Rigid → ∀ (π : TensorFrontier.Hom.Sym.Γ n), ∃! e, D.Extends π e
```

24 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.expr.graphs"></a>

### [`Hom.Sym.Expr.graphs`](../TensorFrontier/ExpressionGraph.lean#L91)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] {S : Finset (TensorFrontier.Hom.Sym.Name n)}
  {m : TensorFrontier.Model} {k : ℕ} {f : TensorFrontier.Hom.Sym.Term F n},
  TensorFrontier.Hom.Sym.Expr m k S f → TensorFrontier.Hom.Sym.Expansion m k S f
```

139 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.marked.kind"></a>

### [`Hom.Sym.Marked.kind`](../TensorFrontier/MarkedKind.lean#L79)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] {m : TensorFrontier.Model}
  (D : TensorFrontier.Hom.Sym.DAG F n) (A : TensorFrontier.Hom.Sym.Address n D.lift) [CharZero F],
  D.Kind m → (TensorFrontier.Hom.Sym.Marked.gates D A).Kind m
```

91 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.marked.rigid"></a>

### [`Hom.Sym.Marked.rigid`](../TensorFrontier/Rigid.lean#L49)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] (D : TensorFrontier.Hom.Sym.DAG F n)
  (A : TensorFrontier.Hom.Sym.Address n D.lift) [CharZero F],
  D.Sparse → (TensorFrontier.Hom.Sym.Marked.gates D A).Rigid
```

85 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.marked.rooted"></a>

### [`Hom.Sym.Marked.rooted`](../TensorFrontier/MarkedKind.lean#L49)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] (D : TensorFrontier.Hom.Sym.DAG F n)
  (A : TensorFrontier.Hom.Sym.Address n D.lift),
  D.Rooted → (TensorFrontier.Hom.Sym.Marked.gates D A).Rooted
```

74 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.marked.small"></a>

### [`Hom.Sym.Marked.small`](../TensorFrontier/MarkedKind.lean#L88)

```lean
∀ {n w : ℕ} {F : Type} [inst : Field F] (D : TensorFrontier.Hom.Sym.DAG F n)
  (A : TensorFrontier.Hom.Sym.Address n D.lift),
  D.SmallOrbits w → (TensorFrontier.Hom.Sym.Marked.gates D A).SmallOrbits w
```

73 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.provides.addressed"></a>

### [`Hom.Sym.Provides.addressed`](../TensorFrontier/GateLayers.lean#L115)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] {m : TensorFrontier.Model} {w : ℕ}
  {I : TensorFrontier.Hom.Sym.Indices n} {p : I.I → TensorFrontier.Hom.Sym.R F n} [Unique I.I],
  TensorFrontier.Hom.Sym.Provides m w I p →
    ∀ (i : I.I),
      ∃ D,
        D.Kind m ∧
          D.SmallOrbits w ∧
            D.val D.root = p i ∧
              D.Rooted ∧ D.Sparse ∧ Nonempty (TensorFrontier.Hom.Sym.Address n D.lift)
```

65 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.scoped.average"></a>

### [`Hom.Sym.Scoped.average`](../TensorFrontier/OneName.lean#L92)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] {S U : Finset (TensorFrontier.Hom.Sym.Name n)}
  {m : TensorFrontier.Model} {k : ℕ} {p : TensorFrontier.Hom.Sym.R F n} [CharZero F],
  S ⊆ U →
    U.card ≤ k →
      TensorFrontier.Hom.Sym.Scoped m k U p →
        TensorFrontier.Hom.Sym.Scoped m k S (TensorFrontier.Hom.Sym.avg S p)
```

94 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.symmetric.representable"></a>

### [`Hom.Sym.Symmetric.representable`](../TensorFrontier/SymmetricLower.lean#L81)

```lean
∀ {F : Type} [inst : Field F] {m : TensorFrontier.Model} [CharZero F]
  {P : (n : ℕ) → TensorFrontier.Hom.Sym.R F n},
  TensorFrontier.Hom.Sym.Symmetric m P → TensorFrontier.Hom.Representable m P
```

463 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.characterization"></a>

### [`Hom.Sym.characterization`](../TensorFrontier/SymmetricUpper.lean#L83)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] (m : TensorFrontier.Model)
  (p : (n : ℕ) → TensorFrontier.Hom.Sym.R F n),
  TensorFrontier.Hom.Sym.Symmetric m p ↔ TensorFrontier.Hom.Representable m p
```

665 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.sym.context_table"></a>

### [`Hom.Sym.context_table`](../TensorFrontier/GatePlans.lean#L97)

```lean
∀ {n : ℕ} {m : TensorFrontier.Model} {k : ℕ} {P : TensorFrontier.Hom.Pattern} {W U : Finset P.V}
  {d : ℕ} (F : Type) [inst : Field F] (f : P.V → Fin n),
  P.Plan m k U →
    TensorFrontier.Hom.Sym.Context m k d U W →
      TensorFrontier.Hom.Sym.Provides m (TensorFrontier.Hom.Sym.price n d)
        (TensorFrontier.Hom.Sym.keys n W) (TensorFrontier.Hom.Sym.table F U W f)
```

203 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.pattern_upper"></a>

### [`Hom.Sym.pattern_upper`](../TensorFrontier/SymmetricUpper.lean#L48)

```lean
∀ {k : ℕ} {m : TensorFrontier.Model} {P : TensorFrontier.Hom.Pattern} (F : Type) [inst : Field F]
  (n : ℕ),
  P.Width m k →
    TensorFrontier.Hom.Sym.Realizes m (TensorFrontier.Hom.Sym.price n (k + 1)) (P.polynomial F n)
```

252 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.sym.presentation_upper"></a>

### [`Hom.Sym.presentation_upper`](../TensorFrontier/SymmetricUpper.lean#L69)

```lean
∀ {F : Type} [inst : Field F] {n k : ℕ} {m : TensorFrontier.Model}
  {p : TensorFrontier.Hom.Sym.R F n},
  TensorFrontier.Hom.Presented m k p →
    TensorFrontier.Hom.Sym.Realizes m (TensorFrontier.Hom.Sym.price n (k + 1)) p
```

258 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.sym.product_of_powers"></a>

### [`Hom.Sym.product_of_powers`](../TensorFrontier/SymmetricProducts.lean#L44)

```lean
∀ {F B : Type} [inst : Field F] [CharZero F] [inst_2 : CommRing B] [inst_3 : Algebra F B]
  (A : Subalgebra F B) (L : Multiset B),
  (∀ (r : ℕ), (Multiset.map (fun x => x ^ r) L).sum ∈ A) → L.prod ∈ A
```

2 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.sym.rigid_characterization"></a>

### [`Hom.Sym.rigid_characterization`](../TensorFrontier/RigidSymmetry.lean#L61)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] (m : TensorFrontier.Model)
  (p : (n : ℕ) → TensorFrontier.Hom.Sym.R F n),
  TensorFrontier.Hom.Sym.RigidSymmetric m p ↔ TensorFrontier.Hom.Representable m p
```

725 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.sym.rigid_iff"></a>

### [`Hom.Sym.rigid_iff`](../TensorFrontier/RigidSymmetry.lean#L72)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] (m : TensorFrontier.Model)
  (p : (n : ℕ) → TensorFrontier.Hom.Sym.R F n),
  TensorFrontier.Hom.Sym.RigidSymmetric m p ↔ TensorFrontier.Hom.Sym.Symmetric m p
```

729 local declarations including the result. External theorems [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.sym.rigid_upper"></a>

### [`Hom.Sym.rigid_upper`](../TensorFrontier/RigidSymmetry.lean#L54)

```lean
∀ {F : Type} [inst : Field F] {n k : ℕ} {m : TensorFrontier.Model} [CharZero F]
  {p : TensorFrontier.Hom.Sym.R F n},
  TensorFrontier.Hom.Presented m k p →
    ∃ D,
      D.Rooted ∧
        D.Rigid ∧
          D.Kind m ∧ D.SmallOrbits (TensorFrontier.Hom.Sym.price n (k + 1)) ∧ D.val D.root = p
```

339 local declarations including the result. External theorems [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="theorem-hom.actual_degree"></a>

### [`Hom.actual_degree`](../TensorFrontier/ActualDegree.lean#L54)

```lean
∀ {K T : Type} [inst : Field K] {n : ℕ} [inst_1 : Fintype T] {G : T → TensorFrontier.Hom.Pattern}
  {c : T → K} [CharZero K],
  TensorFrontier.Hom.Reduced G →
    (∀ (i : T), c i ≠ 0) →
      (∀ (i : T), (G i).l ≤ n ∧ (G i).r ≤ n) →
        ∀ (i : T), (G i).deg ≤ (TensorFrontier.Hom.source G c n).totalDegree
```

46 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.exclusion"></a>

### [`Hom.exclusion`](../TensorFrontier/ExcludedGrid.lean#L52)

```lean
∀ (m : TensorFrontier.Model), TensorFrontier.Hom.Exclusion m
```

626 local declarations including the result. External theorems [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052)

<a id="theorem-hom.forest_theorem"></a>

### [`Hom.forest_theorem`](../TensorFrontier/Forest.lean#L101)

```lean
TensorFrontier.Hom.ForestTheorem
```

294 local declarations including the result. External theorems [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052)

<a id="theorem-hom.grid_of_crossing"></a>

### [`Hom.grid_of_crossing`](../TensorFrontier/ExcludedGrid.lean#L21)

```lean
∀ {P : TensorFrontier.Hom.Pattern} {m n d : ℕ} (c : TensorFrontier.Route.Crossing P.Adj m d),
  0 < n →
    n * n < m →
      Fintype.card (Fin n → Fin m) * (n * n) < d →
        Nonempty (TensorFrontier.Hom.Minor P (TensorFrontier.Hom.adjacent n))
```

210 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.grid_theorem"></a>

### [`Hom.grid_theorem`](../TensorFrontier/ExcludedGrid.lean#L41)

```lean
TensorFrontier.Hom.GridTheorem
```

518 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.obstruction"></a>

### [`Hom.obstruction`](../TensorFrontier/Obstruction.lean#L10)

```lean
∀ (m : TensorFrontier.Model) (k : ℕ),
  ∃ G,
    ∃ (t : TensorFrontier.State.Family m G),
      ∀ (P : TensorFrontier.Hom.Pattern) (B : ℕ),
        P.Width m k → ¬{ G := G, regular := ⋯ }.Eligible P B
```

247 local declarations including the result. External theorems [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E036](DEPENDENCIES.md#e036) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083)

<a id="theorem-hom.recover_positive"></a>

### [`Hom.recover_positive`](../TensorFrontier/Positive.lean#L56)

```lean
∀ {F : Type} [inst : Field F] {T : Type} [inst_1 : Fintype T] {G : T → TensorFrontier.Hom.Pattern}
  {c : T → F} {n d B : ℕ} [CharZero F] {S : TensorFrontier.Hom.Net} {p : ℕ} {i : T},
  TensorFrontier.Hom.NoCancellation c →
    S.Eligible (G i) B →
      (∀ (j : T), (G j).deg ≤ d) →
        1 + TensorFrontier.Hom.overhead S ≤ 2 ^ p →
          (2 ^ p) ^ 4 ≤ n → TensorFrontier.Hom.Recovers S G c n d (2 ^ p)
```

351 local declarations including the result. External theorems [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E076](DEPENDENCIES.md#e076)

<a id="theorem-hom.short_of_width"></a>

### [`Hom.short_of_width`](../TensorFrontier/Exclusion.lean#L75)

```lean
∀ {G : OAI.Hierarchy.IncidenceGraph} {m : TensorFrontier.Model},
  TensorFrontier.Hom.Exclusion m →
    ∀ (family : TensorFrontier.State.Family m G) (A : ℕ),
      0 < A →
        ∃ k,
          ∀ (P : TensorFrontier.Hom.Pattern),
            ¬P.Width m k → ∃ B, { G := G, regular := ⋯ }.Eligible P B ∧ A * B ≤ min P.l P.r
```

352 local declarations including the result. External theorems [E047](DEPENDENCIES.md#e047) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E076](DEPENDENCIES.md#e076) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E083](DEPENDENCIES.md#e083) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086)

<a id="theorem-hom.small_side_support"></a>

### [`Hom.small_side_support`](../TensorFrontier/SmallSide.lean#L92)

```lean
∀ {T F : Type} [inst : Fintype T] [inst_1 : Field F] [CharZero F] {m k t : ℕ}
  {G : T → TensorFrontier.Hom.Pattern} {c : T → F},
  TensorFrontier.Hom.Reduced G →
    (∃ i, c i ≠ 0) →
      (∀ (i : T), c i ≠ 0 → min (G i).l (G i).r ≤ k) →
        Fintype.card T * m ^ k ≤ 2 ^ t →
          TensorFrontier.Moments.cost t 0 + (k + 1) ≤ m →
            ∃ X, TensorFrontier.Hom.combination G c X ≠ 0
```

211 local declarations including the result. No tracked external theorem.

<a id="theorem-hom.width_upper"></a>

### [`Hom.width_upper`](../TensorFrontier/Dynamic.lean#L83)

```lean
∀ {T K : Type} [inst : Fintype T] [inst_1 : Field K] {G : T → TensorFrontier.Hom.Pattern}
  {c : T → K} {k n d : ℕ} {m : TensorFrontier.Model},
  (∀ (i : T), (G i).Width m k) →
    (∀ (i : T), (G i).deg ≤ d) →
      (∀ (i : T), (G i).l ≤ n ∧ (G i).r ≤ n) →
        m.computes (TensorFrontier.Hom.sumCost n (Fintype.card T) d k)
          (TensorFrontier.Hom.source G c n)
```

234 local declarations including the result. External theorems [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069)

<a id="section-model"></a>

## Model

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Model.assemble`](#theorem-model.assemble) | theorem | Core | [ClosedSum.lean#L95](../TensorFrontier/ClosedSum.lean#L95) |
| [`Model.border.circuit`](#theorem-model.border.circuit) | theorem | Core | [ModelComparison.lean#L73](../TensorFrontier/ModelComparison.lean#L73) |
| [`Model.border.homogeneous`](#theorem-model.border.homogeneous) | theorem | Core | [Components.lean#L31](../TensorFrontier/Components.lean#L31) |
| [`Model.realize`](#theorem-model.realize) | theorem | Core | [Simulate.lean#L35](../TensorFrontier/Simulate.lean#L35) |
| [`Model.through.transfer`](#theorem-model.through.transfer) | theorem | Core | [Transfer.lean#L72](../TensorFrontier/Transfer.lean#L72) |

<a id="theorem-model.assemble"></a>

### [`Model.assemble`](../TensorFrontier/ClosedSum.lean#L95)

```lean
∀ {F σ : Type} [inst : Field F] [inst_1 : Fintype σ] {m : TensorFrontier.Model} {s D : ℕ}
  {p : MvPolynomial σ F},
  p.totalDegree ≤ D →
    (∀ d ≤ D, m.border d s p) →
      m.through D (TensorFrontier.Model.componentCost (Fintype.card σ) s D) p
```

142 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E009](DEPENDENCIES.md#e009) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060)

<a id="theorem-model.border.circuit"></a>

### [`Model.border.circuit`](../TensorFrontier/ModelComparison.lean#L73)

```lean
∀ {F σ : Type} [inst : Field F] {m : TensorFrontier.Model} {s d : ℕ} {p : MvPolynomial σ F}
  [inst_1 : Fintype σ],
  m.border d s p →
    TensorFrontier.Model.circuit.border d
      (2 + 3 * TensorFrontier.Model.simBound (Fintype.card σ) s) p
```

123 local declarations including the result. External theorems [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055)

<a id="theorem-model.border.homogeneous"></a>

### [`Model.border.homogeneous`](../TensorFrontier/Components.lean#L31)

```lean
∀ {F σ : Type} [inst : Field F] [inst_1 : Fintype σ] {m : TensorFrontier.Model} {s d : ℕ}
  {p : MvPolynomial σ F},
  m.border d s p →
    (∀ (v : σ →₀ ℕ), p.coeff v ≠ 0 → Finsupp.degree v = d) →
      ∀ (D : ℕ),
        m.through D
          (2 +
            3 *
              TensorFrontier.Model.simBound (Fintype.card σ)
                (TensorFrontier.Model.singleCost s d))
          p
```

132 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060)

<a id="theorem-model.realize"></a>

### [`Model.realize`](../TensorFrontier/Simulate.lean#L35)

```lean
∀ {F σ : Type} [inst : Field F] [inst_1 : Fintype σ] {m : TensorFrontier.Model} {s : ℕ}
  {p : MvPolynomial σ F}, TensorFrontier.Build m ∅ s p → m.computes (2 + 3 * s) p
```

78 local declarations including the result. External theorems [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046)

<a id="theorem-model.through.transfer"></a>

### [`Model.through.transfer`](../TensorFrontier/Transfer.lean#L72)

```lean
∀ {F σ τ : Type} [inst : Field F] [inst_1 : Fintype σ] [inst_2 : Fintype τ]
  {m : TensorFrontier.Model} {s D N : ℕ} {p : MvPolynomial σ F},
  m.through D s p →
    p.totalDegree ≤ D →
      ∀ {g : MvPolynomial τ F},
        TensorFrontier.Quadratic N p g →
          ∀ (d : ℕ), m.border d (TensorFrontier.Model.transferCost s D N (Fintype.card τ)) g
```

145 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060)

<a id="section-moments"></a>

## Moments

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Moments.high_nonzero`](#theorem-moments.high_nonzero) | theorem | Mathlib only | [HighPart.lean#L75](../TensorFrontier/HighPart.lean#L75) |
| [`Moments.sparse`](#theorem-moments.sparse) | theorem | Mathlib only | [Sparse.lean#L42](../TensorFrontier/Sparse.lean#L42) |
| [`Moments.zero_pattern`](#theorem-moments.zero_pattern) | theorem | Mathlib only | [ZeroSet.lean#L22](../TensorFrontier/ZeroSet.lean#L22) |

<a id="theorem-moments.high_nonzero"></a>

### [`Moments.high_nonzero`](../TensorFrontier/HighPart.lean#L75)

```lean
∀ {J I L : Type} [inst : Fintype J] [inst_1 : Field L] {s : Finset I} {d : I → J → ℕ} {c : I → L}
  {k : ℕ} {K B : Type} [inst_2 : Field K] [CharZero K] [inst_4 : Algebra K L] [CharZero L]
  [IsAlgClosed L],
  TensorFrontier.Moments.Rich K L →
    ∀ (a : TensorFrontier.Moments.Orders J) {t m : ℕ},
      TensorFrontier.Moments.Distinct s d c →
        s.card ≤ 2 ^ t →
          (∀ i ∈ s, k ≤ TensorFrontier.Moments.length (d i)) →
            ∀ (w : Finset B) (e : B → J → ℕ) (f : B → L),
              (∀ i ∈ w, TensorFrontier.Moments.length (e i) < k) →
                TensorFrontier.Moments.cost t 0 + k ≤ m →
                  ∃ x,
                    ((TensorFrontier.Moments.value s d c fun j =>
                          TensorFrontier.Moments.moment x (a.val j)) +
                        TensorFrontier.Moments.value w e f fun j =>
                          TensorFrontier.Moments.moment x (a.val j)) ≠
                      0
```

114 local declarations including the result. No tracked external theorem.

<a id="theorem-moments.sparse"></a>

### [`Moments.sparse`](../TensorFrontier/Sparse.lean#L42)

```lean
∀ {J I L : Type} [inst : Fintype J] [inst_1 : Field L] {s : Finset I} {d : I → J → ℕ} {c : I → L}
  {K : Type} [inst_2 : Field K] [CharZero K] [inst_4 : Algebra K L] [CharZero L] [IsAlgClosed L],
  TensorFrontier.Moments.Rich K L →
    ∀ (a : TensorFrontier.Moments.Orders J) (t : ℕ) (A : Finset J),
      TensorFrontier.Moments.Distinct s d c →
        s.card ≤ 2 ^ t →
          (∀ i ∈ s, ∀ j ∈ A, d i j = 0) →
            ∃ z,
              TensorFrontier.Moments.Reach a (TensorFrontier.Moments.cost t A.card) z ∧
                (∀ (j : J), z j = 0 ↔ j ∈ A) ∧ TensorFrontier.Moments.value s d c z ≠ 0
```

88 local declarations including the result. No tracked external theorem.

<a id="theorem-moments.zero_pattern"></a>

### [`Moments.zero_pattern`](../TensorFrontier/ZeroSet.lean#L22)

```lean
∀ {K L : Type} [inst : Field K] [CharZero K] [inst_2 : Field L] [inst_3 : Algebra K L]
  [IsAlgClosed L],
  TensorFrontier.Moments.Rich K L →
    ∀ {I : Type} [inst : Fintype I] (a : I → ℕ),
      (∀ (i : I), 0 < a i) →
        Function.Injective a →
          ∃ w, ∀ (b : ℕ), 0 < b → (TensorFrontier.Moments.moment w b = 0 ↔ b ∈ Set.range a)
```

18 local declarations including the result. No tracked external theorem.

<a id="section-oddgraph"></a>

## OddGraph

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`OddGraph.candidate_value`](#theorem-oddgraph.candidate_value) | theorem | Core | [Tomar.lean#L28](../TensorFrontier/Tomar.lean#L28) |
| [`OddGraph.certificate`](#theorem-oddgraph.certificate) | theorem | Core | [Tomar.lean#L40](../TensorFrontier/Tomar.lean#L40) |
| [`OddGraph.conjecture_10_3`](#theorem-oddgraph.conjecture_10_3) | theorem | Core | [Tomar.lean#L73](../TensorFrontier/Tomar.lean#L73) |
| [`OddGraph.conjecture_10_3_kappa`](#theorem-oddgraph.conjecture_10_3_kappa) | theorem | Core | [OddRank.lean#L67](../TensorFrontier/OddRank.lean#L67) |
| [`OddGraph.conjecture_10_3_rank`](#theorem-oddgraph.conjecture_10_3_rank) | theorem | Core | [OddRank.lean#L62](../TensorFrontier/OddRank.lean#L62) |
| [`OddGraph.limit`](#theorem-oddgraph.limit) | theorem | Core | [GraphLimits.lean#L16](../TensorFrontier/GraphLimits.lean#L16) |
| [`OddGraph.lower`](#theorem-oddgraph.lower) | theorem | Core | [RectangleBound.lean#L18](../TensorFrontier/RectangleBound.lean#L18) |
| [`OddGraph.maximum`](#theorem-oddgraph.maximum) | theorem | Core | [ProbabilityMass.lean#L71](../TensorFrontier/ProbabilityMass.lean#L71) |
| [`OddGraph.metric_maximum`](#theorem-oddgraph.metric_maximum) | theorem | Core | [Tomar.lean#L62](../TensorFrontier/Tomar.lean#L62) |
| [`OddGraph.planar_max`](#theorem-oddgraph.planar_max) | theorem | Core | [Planar.lean#L49](../TensorFrontier/Planar.lean#L49) |
| [`OddGraph.point_selection`](#theorem-oddgraph.point_selection) | theorem | Core | [Planar.lean#L36](../TensorFrontier/Planar.lean#L36) |
| [`OddGraph.realization`](#theorem-oddgraph.realization) | theorem | Core | [OddRank.lean#L29](../TensorFrontier/OddRank.lean#L29) |
| [`OddGraph.spectral_upper`](#theorem-oddgraph.spectral_upper) | theorem | Core | [OddRank.lean#L40](../TensorFrontier/OddRank.lean#L40) |
| [`OddGraph.values_eq`](#theorem-oddgraph.values_eq) | theorem | Core | [ProbabilityMass.lean#L62](../TensorFrontier/ProbabilityMass.lean#L62) |

<a id="theorem-oddgraph.candidate_value"></a>

### [`OddGraph.candidate_value`](../TensorFrontier/Tomar.lean#L28)

```lean
∀ {m : ℕ},
  2 ≤ m →
    ∀ (k i : TensorFrontier.OddGraph.Vertex m),
      TensorFrontier.OddGraph.candidate k i =
        if i = k then 1 / (2 * ↑m + 3) else (↑m + 1) / (↑m * (2 * ↑m + 3))
```

14 local declarations including the result. No tracked external theorem.

<a id="theorem-oddgraph.certificate"></a>

### [`OddGraph.certificate`](../TensorFrontier/Tomar.lean#L40)

```lean
∀ {m : ℕ} {X : Type u_1} [inst : MetricSpace X] (x : TensorFrontier.OddGraph.Vertex m → X),
  TensorFrontier.CAT0 X →
    2 ≤ m →
      ∃ k,
        TensorFrontier.OddGraph.candidate k ∈ TensorFrontier.OddGraph.probability m ∧
          TensorFrontier.OddGraph.complementSum x ≤
            TensorFrontier.OddGraph.formula (2 * m + 1) *
              TensorFrontier.OddGraph.joint x (TensorFrontier.OddGraph.candidate k)
```

482 local declarations including the result. No tracked external theorem.

<a id="theorem-oddgraph.conjecture_10_3"></a>

### [`OddGraph.conjecture_10_3`](../TensorFrontier/Tomar.lean#L73)

```lean
∀ {m d : ℕ} (F : Type u_2) [inst : Field F],
  2 ≤ d →
    2 ≤ m →
      TensorFrontier.OddGraph.tau F m d = TensorFrontier.OddGraph.formula (2 * m + 1) ∧
        ∀ (Y : Type u_3) [inst : MetricSpace Y],
          TensorFrontier.CAT0 Y →
            ∀ (p : Fin (2 * m + 1) → Y),
              ∑ i, ∑ j with i < j ∧ TensorFrontier.OddGraph.Adj i j, dist (p i) (p j) ≤
                TensorFrontier.OddGraph.formula (2 * m + 1) *
                  sSup (TensorFrontier.OddGraph.joint p '' TensorFrontier.OddGraph.probability m)
```

699 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E111](DEPENDENCIES.md#e111) [E112](DEPENDENCIES.md#e112) [E113](DEPENDENCIES.md#e113) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-oddgraph.conjecture_10_3_kappa"></a>

### [`OddGraph.conjecture_10_3_kappa`](../TensorFrontier/OddRank.lean#L67)

```lean
∀ {m : ℕ}, 2 ≤ m → TensorFrontier.OddGraph.kappa m = (↑m - 1) * (2 * ↑m + 3) ^ 2 / (4 * (↑m + 1))
```

680 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E111](DEPENDENCIES.md#e111) [E112](DEPENDENCIES.md#e112) [E113](DEPENDENCIES.md#e113) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-oddgraph.conjecture_10_3_rank"></a>

### [`OddGraph.conjecture_10_3_rank`](../TensorFrontier/OddRank.lean#L62)

```lean
∀ {F : Type u_1} [inst : Field F] {m d : ℕ},
  2 ≤ d → 2 ≤ m → TensorFrontier.OddGraph.tau F m d = (↑m - 1) * (2 * ↑m + 3) ^ 2 / (4 * (↑m + 1))
```

680 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E111](DEPENDENCIES.md#e111) [E112](DEPENDENCIES.md#e112) [E113](DEPENDENCIES.md#e113) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-oddgraph.limit"></a>

### [`OddGraph.limit`](../TensorFrontier/GraphLimits.lean#L16)

```lean
∀ {m d : ℕ} (F : Type u_2) [inst : Field F] [inst_1 : NeZero d],
  2 ≤ d →
    2 ≤ m →
      Filter.Tendsto
        (fun s => Real.logb ↑d ↑((TensorFrontier.OddGraph.tensor F m d).power s).cpRank / ↑s)
        Filter.atTop (nhds ((↑m - 1) * (2 * ↑m + 3) ^ 2 / (4 * (↑m + 1))))
```

692 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E111](DEPENDENCIES.md#e111) [E112](DEPENDENCIES.md#e112) [E113](DEPENDENCIES.md#e113) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-oddgraph.lower"></a>

### [`OddGraph.lower`](../TensorFrontier/RectangleBound.lean#L18)

```lean
∀ {F : Type u_1} [inst : Field F] {m d : ℕ},
  2 ≤ d → 2 ≤ m → TensorFrontier.Polygon.target m ≤ TensorFrontier.OddGraph.tau F m d
```

134 local declarations including the result. External theorems [E111](DEPENDENCIES.md#e111) [E112](DEPENDENCIES.md#e112) [E113](DEPENDENCIES.md#e113)

<a id="theorem-oddgraph.maximum"></a>

### [`OddGraph.maximum`](../TensorFrontier/ProbabilityMass.lean#L71)

```lean
∀ {m : ℕ} {X : Type u_1} [inst : MetricSpace X] (x : TensorFrontier.OddGraph.Vertex m → X),
  ∃ p ∈ TensorFrontier.OddGraph.probability m,
    (∀ q ∈ TensorFrontier.OddGraph.probability m,
        TensorFrontier.OddGraph.joint x q ≤ TensorFrontier.OddGraph.joint x p) ∧
      TensorFrontier.Polygon.content (TensorFrontier.OddGraph.sequence x) (2 * m + 1) =
        TensorFrontier.OddGraph.joint x p
```

27 local declarations including the result. No tracked external theorem.

<a id="theorem-oddgraph.metric_maximum"></a>

### [`OddGraph.metric_maximum`](../TensorFrontier/Tomar.lean#L62)

```lean
∀ {m : ℕ} {X : Type u_1} [inst : MetricSpace X] (x : TensorFrontier.OddGraph.Vertex m → X),
  TensorFrontier.CAT0 X →
    2 ≤ m →
      ∃ p,
        (∀ (i : TensorFrontier.OddGraph.Vertex m), 0 ≤ p i) ∧
          ∑ i, p i = 1 ∧
            (∀ (q : TensorFrontier.OddGraph.Vertex m → ℝ),
                (∀ (i : TensorFrontier.OddGraph.Vertex m), 0 ≤ q i) →
                  ∑ i, q i = 1 →
                    TensorFrontier.OddGraph.joint x q ≤ TensorFrontier.OddGraph.joint x p) ∧
              TensorFrontier.OddGraph.complementSum x ≤
                TensorFrontier.OddGraph.formula (2 * m + 1) * TensorFrontier.OddGraph.joint x p
```

494 local declarations including the result. No tracked external theorem.

<a id="theorem-oddgraph.planar_max"></a>

### [`OddGraph.planar_max`](../TensorFrontier/Planar.lean#L49)

```lean
∀ {m : ℕ},
  2 ≤ m →
    ∀ (p : Fin (2 * m + 1) → EuclideanSpace ℝ (Fin 2)),
      ∃ k,
        0 ≤
          (↑m ^ 2 - 1) * ∑ i, dist (p i) (p (i + 1)) -
              ∑ i, ∑ j with i < j ∧ TensorFrontier.OddGraph.Adj i j, dist (p i) (p j) -
            (↑m - 1) * ∑ j, dist (p k) (p j)
```

462 local declarations including the result. No tracked external theorem.

<a id="theorem-oddgraph.point_selection"></a>

### [`OddGraph.point_selection`](../TensorFrontier/Planar.lean#L36)

```lean
∀ {m : ℕ} {X : Type u_1} [inst : MetricSpace X] (x : TensorFrontier.OddGraph.Vertex m → X),
  TensorFrontier.CAT0 X →
    2 ≤ m →
      ∃ k,
        0 ≤
          (↑m ^ 2 - 1) * TensorFrontier.OddGraph.perimeter x -
              TensorFrontier.OddGraph.complementSum x -
            (↑m - 1) * ∑ j, dist (x k) (x j)
```

459 local declarations including the result. No tracked external theorem.

<a id="theorem-oddgraph.realization"></a>

### [`OddGraph.realization`](../TensorFrontier/OddRank.lean#L29)

```lean
∀ {m d : ℕ} (F : Type u_3) [inst : Field F],
  2 ≤ d →
    2 ≤ m →
      ∃ X x P,
        TensorFrontier.CAT0 X ∧
          TensorFrontier.Polygon.Period P (2 * m + 1) ∧
            TensorFrontier.Polygon.MassBound P (2 * m + 1) 1 ∧
              TensorFrontier.OddGraph.tau F m d = TensorFrontier.Polygon.edges P (2 * m + 1)
```

124 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-oddgraph.spectral_upper"></a>

### [`OddGraph.spectral_upper`](../TensorFrontier/OddRank.lean#L40)

```lean
∀ {F : Type u_1} [inst : Field F] {m d : ℕ},
  2 ≤ d → 2 ≤ m → TensorFrontier.OddGraph.tau F m d ≤ TensorFrontier.OddGraph.kappa m
```

564 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E105](DEPENDENCIES.md#e105) [E117](DEPENDENCIES.md#e117) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E196](DEPENDENCIES.md#e196)

<a id="theorem-oddgraph.values_eq"></a>

### [`OddGraph.values_eq`](../TensorFrontier/ProbabilityMass.lean#L62)

```lean
∀ {m : ℕ} {X : Type u_1} [inst : MetricSpace X] (x : TensorFrontier.OddGraph.Vertex m → X),
  TensorFrontier.Polygon.values (TensorFrontier.OddGraph.sequence x) (2 * m + 1) =
    TensorFrontier.OddGraph.joint x '' TensorFrontier.OddGraph.probability m
```

23 local declarations including the result. No tracked external theorem.

<a id="section-param"></a>

## Param

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Param.Test.weight_bound`](#theorem-param.test.weight_bound) | theorem | Core | [Verifiers.lean#L37](../TensorFrontier/Verifiers.lean#L37) |
| [`Param.inclusion`](#theorem-param.inclusion) | theorem | Core | [Verifiers.lean#L74](../TensorFrontier/Verifiers.lean#L74) |
| [`Param.inclusion_deg`](#theorem-param.inclusion_deg) | theorem | Core | [Verifiers.lean#L85](../TensorFrontier/Verifiers.lean#L85) |

<a id="theorem-param.test.weight_bound"></a>

### [`Param.Test.weight_bound`](../TensorFrontier/Verifiers.lean#L37)

```lean
∀ {F : Type} [inst : Field F] {t : ℕ} (G : TensorFrontier.Param.Test F t),
  ∃ u,
    OAI.Computability.VPVNP.PolynomiallyBounded u ∧
      ∀ (n k : ℕ), (G.weight n k).totalDegree ≤ u (n + k)
```

26 local declarations including the result. External theorems [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024)

<a id="theorem-param.inclusion"></a>

### [`Param.inclusion`](../TensorFrontier/Verifiers.lean#L74)

```lean
∀ (F : Type) [inst : Field F] (t : ℕ), TensorFrontier.Param.VFPT F ⊆ TensorFrontier.Param.VW F t
```

36 local declarations including the result. External theorems [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024)

<a id="theorem-param.inclusion_deg"></a>

### [`Param.inclusion_deg`](../TensorFrontier/Verifiers.lean#L85)

```lean
∀ (F : Type) [inst : Field F] (t : ℕ),
  TensorFrontier.Param.VFPTdeg F ⊆ TensorFrontier.Param.VWdeg F t
```

40 local declarations including the result. External theorems [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024)

<a id="section-polygon"></a>

## Polygon

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Polygon.conjecture_10_3_metric`](#theorem-polygon.conjecture_10_3_metric) | theorem | Mathlib only | [AllPolygon.lean#L62](../TensorFrontier/AllPolygon.lean#L62) |
| [`Polygon.max_m`](#theorem-polygon.max_m) | theorem | Mathlib only | [AllPolygon.lean#L55](../TensorFrontier/AllPolygon.lean#L55) |
| [`Polygon.selection_all`](#theorem-polygon.selection_all) | theorem | Mathlib only | [AllPolygon.lean#L30](../TensorFrontier/AllPolygon.lean#L30) |

<a id="theorem-polygon.conjecture_10_3_metric"></a>

### [`Polygon.conjecture_10_3_metric`](../TensorFrontier/AllPolygon.lean#L62)

```lean
∀ {X : Type u_1} [inst : MetricSpace X] {P : TensorFrontier.Polygon.Seq X} {m : ℕ},
  TensorFrontier.CAT0 X →
    TensorFrontier.Polygon.Period P (2 * m + 1) →
      2 ≤ m →
        TensorFrontier.Polygon.edges P (2 * m + 1) ≤
          TensorFrontier.Polygon.target m * TensorFrontier.Polygon.content P (2 * m + 1)
```

445 local declarations including the result. No tracked external theorem.

<a id="theorem-polygon.max_m"></a>

### [`Polygon.max_m`](../TensorFrontier/AllPolygon.lean#L55)

```lean
∀ {X : Type u_1} [inst : MetricSpace X] {P : TensorFrontier.Polygon.Seq X} {m : ℕ},
  TensorFrontier.CAT0 X →
    TensorFrontier.Polygon.Period P (2 * m + 1) →
      2 ≤ m →
        ∃ i < 2 * m + 1,
          TensorFrontier.Polygon.energy P (2 * m + 1) / 2 +
              (↑m - 1) * TensorFrontier.Polygon.row P (2 * m + 1) (P i) ≤
            ↑m ^ 2 * TensorFrontier.Polygon.length P (2 * m + 1)
```

423 local declarations including the result. No tracked external theorem.

<a id="theorem-polygon.selection_all"></a>

### [`Polygon.selection_all`](../TensorFrontier/AllPolygon.lean#L30)

```lean
∀ {X : Type u_1} [inst : MetricSpace X] {P : TensorFrontier.Polygon.Seq X} {m : ℕ},
  TensorFrontier.CAT0 X →
    TensorFrontier.Polygon.Period P (2 * m + 1) → 2 ≤ m → TensorFrontier.Polygon.Selects P m
```

421 local declarations including the result. No tracked external theorem.

<a id="section-rainbow"></a>

## Rainbow

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Rainbow.color`](#theorem-rainbow.color) | theorem | Core | [Rainbow.lean#L102](../TensorFrontier/Rainbow.lean#L102) |
| [`Rainbow.even_rate`](#theorem-rainbow.even_rate) | theorem | Core | [ExplicitClique.lean#L17](../TensorFrontier/ExplicitClique.lean#L17) |
| [`Rainbow.explicit`](#theorem-rainbow.explicit) | theorem | Core | [ExplicitClique.lean#L38](../TensorFrontier/ExplicitClique.lean#L38) |
| [`Rainbow.forget_eq`](#theorem-rainbow.forget_eq) | theorem | Core | [EdgeProjection.lean#L49](../TensorFrontier/EdgeProjection.lean#L49) |
| [`Rainbow.not_fixed_parameter`](#theorem-rainbow.not_fixed_parameter) | theorem | Core | [ExplicitClique.lean#L56](../TensorFrontier/ExplicitClique.lean#L56) |
| [`Rainbow.ordinary`](#theorem-rainbow.ordinary) | theorem | Core | [OrdinaryClique.lean#L59](../TensorFrontier/OrdinaryClique.lean#L59) |
| [`Rainbow.ordinary_exact`](#theorem-rainbow.ordinary_exact) | theorem | Core | [OrdinaryClique.lean#L69](../TensorFrontier/OrdinaryClique.lean#L69) |
| [`Rainbow.projection_eq`](#theorem-rainbow.projection_eq) | theorem | Core | [RainbowProjection.lean#L38](../TensorFrontier/RainbowProjection.lean#L38) |
| [`Rainbow.rate`](#theorem-rainbow.rate) | theorem | Core | [ExplicitClique.lean#L30](../TensorFrontier/ExplicitClique.lean#L30) |
| [`Rainbow.separation`](#theorem-rainbow.separation) | theorem | Core | [ExplicitClique.lean#L68](../TensorFrontier/ExplicitClique.lean#L68) |
| [`Rainbow.slopes`](#theorem-rainbow.slopes) | theorem | Core | [ExplicitClique.lean#L51](../TensorFrontier/ExplicitClique.lean#L51) |
| [`Rainbow.transfer`](#theorem-rainbow.transfer) | theorem | Core | [ColorCost.lean#L24](../TensorFrontier/ColorCost.lean#L24) |
| [`Rainbow.uncolored`](#theorem-rainbow.uncolored) | theorem | Core | [ColorCost.lean#L72](../TensorFrontier/ColorCost.lean#L72) |
| [`Rainbow.uniform_exact`](#theorem-rainbow.uniform_exact) | theorem | Core | [OrdinaryClique.lean#L78](../TensorFrontier/OrdinaryClique.lean#L78) |
| [`Rainbow.vertex_edge`](#theorem-rainbow.vertex_edge) | theorem | Core | [OrdinaryClique.lean#L31](../TensorFrontier/OrdinaryClique.lean#L31) |

<a id="theorem-rainbow.color"></a>

### [`Rainbow.color`](../TensorFrontier/Rainbow.lean#L102)

```lean
∀ {k n : ℕ} {F : Type} [inst : Field F],
  0 < k →
    k ≤ n →
      ∀ (w : Finset (Fin n) → F),
        ∃ c,
          (TensorFrontier.Rainbow.active k w).card ≤
            k ^ k * (TensorFrontier.Robust.support (TensorFrontier.Rainbow.weights c w)).card
```

15 local declarations including the result. No tracked external theorem.

<a id="theorem-rainbow.even_rate"></a>

### [`Rainbow.even_rate`](../TensorFrontier/ExplicitClique.lean#L17)

```lean
∀ (t : ℕ), 0 < t → ↑(2 * t) / √(8 * ↑(2 * t ⌈/⌉ 2)) = √(2 * ↑t) / 2
```

2 local declarations including the result. No tracked external theorem.

<a id="theorem-rainbow.explicit"></a>

### [`Rainbow.explicit`](../TensorFrontier/ExplicitClique.lean#L38)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F →
    ∀ (b a : ℕ),
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (w : Finset (Fin n) → F),
          (∀ (S : Finset (Fin n)), S.card = TensorFrontier.Rainbow.parameter b → w S ≠ 0) →
            ¬TensorFrontier.Model.circuit.border
                (TensorFrontier.Clique.deg (TensorFrontier.Rainbow.parameter b)) (a * n ^ b)
                (TensorFrontier.Clique.weighted (TensorFrontier.Rainbow.parameter b) w)
```

479 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-rainbow.forget_eq"></a>

### [`Rainbow.forget_eq`](../TensorFrontier/EdgeProjection.lean#L49)

```lean
∀ {n : ℕ} {F : Type} [inst : Field F] (k : ℕ) (w : Finset (Fin n) → F),
  (TensorFrontier.Rainbow.forget F n).hom (TensorFrontier.Clique.weighted k w) =
    TensorFrontier.Rainbow.polynomial k 2 w
```

25 local declarations including the result. No tracked external theorem.

<a id="theorem-rainbow.not_fixed_parameter"></a>

### [`Rainbow.not_fixed_parameter`](../TensorFrontier/ExplicitClique.lean#L56)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F → TensorFrontier.Clique.family F ∉ TensorFrontier.Param.VFPT F
```

546 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-rainbow.ordinary"></a>

### [`Rainbow.ordinary`](../TensorFrontier/OrdinaryClique.lean#L59)

```lean
∀ {k : ℕ} {F : Type} [inst : Field F] {b : ℝ},
  TensorFrontier.Flats F →
    2 ≤ k →
      0 ≤ b →
        b < ↑k / √(8 * ↑(k ⌈/⌉ 2)) →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∀ (w : Finset (Fin n) → F),
              (∀ (S : Finset (Fin n)), S.card = k → w S ≠ 0) →
                ∀ (s : ℕ),
                  ↑s ≤ ↑n ^ b →
                    ¬TensorFrontier.Model.circuit.border (TensorFrontier.Clique.deg k) s
                        (TensorFrontier.Clique.weighted k w)
```

473 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-rainbow.ordinary_exact"></a>

### [`Rainbow.ordinary_exact`](../TensorFrontier/OrdinaryClique.lean#L69)

```lean
∀ {k : ℕ} {F : Type} [inst : Field F] {b : ℝ},
  TensorFrontier.Flats F →
    2 ≤ k →
      0 ≤ b →
        b < ↑k / √(8 * ↑(k ⌈/⌉ 2)) →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ↑n ^ b < ↑(OAI.Computability.VPVNP.circuitSize (TensorFrontier.Clique.poly F n k))
```

477 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-rainbow.projection_eq"></a>

### [`Rainbow.projection_eq`](../TensorFrontier/RainbowProjection.lean#L38)

```lean
∀ {k n r : ℕ} {F : Type} [inst : Field F],
  2 ≤ r →
    r ≤ k →
      ∀ (c : Fin n → Fin k) (w : Finset (Fin n) → F),
        (TensorFrontier.Rainbow.project F r c).hom (TensorFrontier.Rainbow.polynomial k r w) =
          TensorFrontier.Robust.polynomial r (TensorFrontier.Rainbow.weights c w)
```

32 local declarations including the result. No tracked external theorem.

<a id="theorem-rainbow.rate"></a>

### [`Rainbow.rate`](../TensorFrontier/ExplicitClique.lean#L30)

```lean
∀ (b : ℕ),
  ↑(TensorFrontier.Rainbow.parameter b) / √(8 * ↑(TensorFrontier.Rainbow.parameter b ⌈/⌉ 2)) =
    ↑b + 1
```

4 local declarations including the result. No tracked external theorem.

<a id="theorem-rainbow.separation"></a>

### [`Rainbow.separation`](../TensorFrontier/ExplicitClique.lean#L68)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F → TensorFrontier.Param.VFPT F ⊂ TensorFrontier.Param.VW F 1
```

562 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E027](DEPENDENCIES.md#e027) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-rainbow.slopes"></a>

### [`Rainbow.slopes`](../TensorFrontier/ExplicitClique.lean#L51)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.Flats F →
    ∀ (b : ℕ),
      TensorFrontier.Clique.Lower F TensorFrontier.Model.circuit
        (TensorFrontier.Rainbow.parameter b) b
```

481 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-rainbow.transfer"></a>

### [`Rainbow.transfer`](../TensorFrontier/ColorCost.lean#L24)

```lean
∀ {F : Type} [inst : Field F] {s D : ℕ} {σ τ : Type} [inst_1 : Fintype σ] [inst_2 : Fintype τ]
  (φ : OAI.Computability.VPVNP.Projection F σ τ) {p : MvPolynomial σ F},
  p.IsHomogeneous D →
    TensorFrontier.Model.circuit.border D s p →
      ∀ (d : ℕ), TensorFrontier.Model.circuit.border d (2 * (D + 1) ^ 2 * s) (φ.hom p)
```

11 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E030](DEPENDENCIES.md#e030) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061)

<a id="theorem-rainbow.uncolored"></a>

### [`Rainbow.uncolored`](../TensorFrontier/ColorCost.lean#L72)

```lean
∀ {k r : ℕ} {F : Type} [inst : Field F] {b h : ℝ},
  TensorFrontier.Flats F →
    2 ≤ r →
      r ≤ k →
        0 ≤ b → b < h / √(8 * ↑(k ⌈/⌉ r)) → ∀ (A : ℕ), TensorFrontier.Rainbow.Lower F k r A h b
```

444 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-rainbow.uniform_exact"></a>

### [`Rainbow.uniform_exact`](../TensorFrontier/OrdinaryClique.lean#L78)

```lean
∀ {k r : ℕ} {F : Type} [inst : Field F] {b : ℝ},
  TensorFrontier.Flats F →
    2 ≤ r →
      r ≤ k →
        0 ≤ b →
          b < ↑k / √(8 * ↑(k ⌈/⌉ r)) →
            ∀ᶠ (n : ℕ) in Filter.atTop,
              ∀ (w : Finset (Fin n) → F),
                (∀ (S : Finset (Fin n)), S.card = k → w S ≠ 0) →
                  ↑n ^ b <
                    ↑(OAI.Computability.VPVNP.circuitSize
                        (TensorFrontier.Rainbow.polynomial k r w))
```

450 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-rainbow.vertex_edge"></a>

### [`Rainbow.vertex_edge`](../TensorFrontier/OrdinaryClique.lean#L31)

```lean
∀ {k : ℕ} {F : Type} [inst : Field F] {b h : ℝ},
  TensorFrontier.Flats F →
    2 ≤ k →
      0 ≤ b → b < h / √(8 * ↑(k ⌈/⌉ 2)) → ∀ (A : ℕ), TensorFrontier.Rainbow.VertexLower F k A h b
```

469 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="section-results"></a>

## Results

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Results.clique_lower`](#theorem-results.clique_lower) | theorem | Full | [ArithmeticResults.lean#L14](../TensorFrontier/ArithmeticResults.lean#L14) |
| [`Results.clique_not_VFPT`](#theorem-results.clique_not_vfpt) | theorem | Full | [ArithmeticResults.lean#L18](../TensorFrontier/ArithmeticResults.lean#L18) |
| [`Results.deletion_hardness`](#theorem-results.deletion_hardness) | theorem | Full | [ArithmeticResults.lean#L77](../TensorFrontier/ArithmeticResults.lean#L77) |
| [`Results.deletion_lower`](#theorem-results.deletion_lower) | theorem | Full | [ArithmeticResults.lean#L70](../TensorFrontier/ArithmeticResults.lean#L70) |
| [`Results.explicit_clique`](#theorem-results.explicit_clique) | theorem | Full | [ArithmeticResults.lean#L47](../TensorFrontier/ArithmeticResults.lean#L47) |
| [`Results.longer_lists`](#theorem-results.longer_lists) | theorem | Full | [ArithmeticResults.lean#L126](../TensorFrontier/ArithmeticResults.lean#L126) |
| [`Results.no_VP`](#theorem-results.no_vp) | theorem | Full | [ArithmeticResults.lean#L115](../TensorFrontier/ArithmeticResults.lean#L115) |
| [`Results.ordinary_clique`](#theorem-results.ordinary_clique) | theorem | Full | [ArithmeticResults.lean#L42](../TensorFrontier/ArithmeticResults.lean#L42) |
| [`Results.recognition`](#theorem-results.recognition) | theorem | Full | [ArithmeticResults.lean#L136](../TensorFrontier/ArithmeticResults.lean#L136) |
| [`Results.rigid_symmetry`](#theorem-results.rigid_symmetry) | theorem | Full | [ArithmeticResults.lean#L104](../TensorFrontier/ArithmeticResults.lean#L104) |
| [`Results.robust_clique`](#theorem-results.robust_clique) | theorem | Full | [ArithmeticResults.lean#L27](../TensorFrontier/ArithmeticResults.lean#L27) |
| [`Results.separation_by_triangles`](#theorem-results.separation_by_triangles) | theorem | Full | [ArithmeticResults.lean#L53](../TensorFrontier/ArithmeticResults.lean#L53) |
| [`Results.signed`](#theorem-results.signed) | theorem | Full | [ArithmeticResults.lean#L94](../TensorFrontier/ArithmeticResults.lean#L94) |
| [`Results.signed_components`](#theorem-results.signed_components) | theorem | Full | [ArithmeticResults.lean#L110](../TensorFrontier/ArithmeticResults.lean#L110) |
| [`Results.signed_slack`](#theorem-results.signed_slack) | theorem | Full | [ArithmeticResults.lean#L120](../TensorFrontier/ArithmeticResults.lean#L120) |
| [`Results.single`](#theorem-results.single) | theorem | Full | [ArithmeticResults.lean#L82](../TensorFrontier/ArithmeticResults.lean#L82) |
| [`Results.single_orbits`](#theorem-results.single_orbits) | theorem | Full | [ArithmeticResults.lean#L151](../TensorFrontier/ArithmeticResults.lean#L151) |
| [`Results.single_symmetry`](#theorem-results.single_symmetry) | theorem | Full | [ArithmeticResults.lean#L88](../TensorFrontier/ArithmeticResults.lean#L88) |
| [`Results.subgraph_classification`](#theorem-results.subgraph_classification) | theorem | Full | [ArithmeticResults.lean#L65](../TensorFrontier/ArithmeticResults.lean#L65) |
| [`Results.subgraph_lower`](#theorem-results.subgraph_lower) | theorem | Full | [ArithmeticResults.lean#L58](../TensorFrontier/ArithmeticResults.lean#L58) |
| [`Results.symmetry`](#theorem-results.symmetry) | theorem | Full | [ArithmeticResults.lean#L99](../TensorFrontier/ArithmeticResults.lean#L99) |
| [`Results.uncolored`](#theorem-results.uncolored) | theorem | Full | [ArithmeticResults.lean#L32](../TensorFrontier/ArithmeticResults.lean#L32) |
| [`Results.unlimited_lists`](#theorem-results.unlimited_lists) | theorem | Full | [ArithmeticResults.lean#L131](../TensorFrontier/ArithmeticResults.lean#L131) |
| [`Results.vertex_edge`](#theorem-results.vertex_edge) | theorem | Full | [ArithmeticResults.lean#L37](../TensorFrontier/ArithmeticResults.lean#L37) |
| [`Results.vfpt_lt_vw1`](#theorem-results.vfpt_lt_vw1) | theorem | Full | [ArithmeticResults.lean#L21](../TensorFrontier/ArithmeticResults.lean#L21) |
| [`Results.vfptdeg_lt_vwdeg1`](#theorem-results.vfptdeg_lt_vwdeg1) | theorem | Full | [ArithmeticResults.lean#L24](../TensorFrontier/ArithmeticResults.lean#L24) |

<a id="theorem-results.clique_lower"></a>

### [`Results.clique_lower`](../TensorFrontier/ArithmeticResults.lean#L14)

```lean
∀ (F : Type) [inst : Field F] (m : TensorFrontier.Model) (b : ℕ),
  ∃ k, TensorFrontier.Clique.Lower F m k b
```

221 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.clique_not_vfpt"></a>

### [`Results.clique_not_VFPT`](../TensorFrontier/ArithmeticResults.lean#L18)

```lean
∀ (F : Type) [inst : Field F], TensorFrontier.Clique.family F ∉ TensorFrontier.Param.VFPT F
```

291 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.deletion_hardness"></a>

### [`Results.deletion_hardness`](../TensorFrontier/ArithmeticResults.lean#L77)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {I : Type}
  {P : TensorFrontier.Hom.Inj.Saturated.Series I} {c : I → F} (M : TensorFrontier.Model),
  P.FewTypes → P.Large → (∀ (i : I), c i ≠ 0) → ¬P.Exact c M ∧ ¬P.Border c M
```

873 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.deletion_lower"></a>

### [`Results.deletion_lower`](../TensorFrontier/ArithmeticResults.lean#L70)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (D p a b : ℕ),
  ∃ N,
    ∀ g ≥ N,
      ∀ (n m : ℕ) (M : Fin n → Fin m → Bool) (c : F),
        c ≠ 0 →
          (TensorFrontier.Hom.Inj.Saturated.types M).card ≤ D →
            n + m ≤ g ^ p →
              ¬TensorFrontier.Hom.Inj.Saturated.Thin M g →
                ¬TensorFrontier.Model.circuit.border (TensorFrontier.Hom.Inj.Saturated.degree M)
                    (a * (n + m) ^ b)
                    (MvPolynomial.C c * TensorFrontier.Hom.Inj.Saturated.polynomial M F)
```

853 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.explicit_clique"></a>

### [`Results.explicit_clique`](../TensorFrontier/ArithmeticResults.lean#L47)

```lean
∀ (F : Type) [inst : Field F] (b a : ℕ),
  have k := 4 * (b + 1) ^ 2;
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (w : Finset (Fin n) → F),
      (∀ (S : Finset (Fin n)), S.card = k → w S ≠ 0) →
        ¬TensorFrontier.Model.circuit.border (TensorFrontier.Clique.deg k) (a * n ^ b)
            (TensorFrontier.Clique.weighted k w)
```

481 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.longer_lists"></a>

### [`Results.longer_lists`](../TensorFrontier/ArithmeticResults.lean#L126)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F} {δ : ℝ}
  (m : TensorFrontier.Model),
  P.Total →
    0 < δ →
      δ < 1 / 2 →
        (∀ᶠ (n : ℕ) in Filter.atTop, ↑(P.count n) ≤ Real.exp (↑n ^ (1 / 2 - δ))) →
          OAI.Computability.VPVNP.PolynomiallyBounded P.degree → P.BorderEasy m → P.Bounded m
```

1775 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.no_vp"></a>

### [`Results.no_VP`](../TensorFrontier/ArithmeticResults.lean#L115)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F},
  P.Total →
    OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
      OAI.Computability.VPVNP.PolynomiallyBounded P.count →
        ¬P.Bounded TensorFrontier.Model.circuit →
          ¬P.Easy TensorFrontier.Model.circuit ∧ ¬P.BorderEasy TensorFrontier.Model.circuit
```

1785 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.ordinary_clique"></a>

### [`Results.ordinary_clique`](../TensorFrontier/ArithmeticResults.lean#L42)

```lean
∀ (F : Type) [inst : Field F] {k : ℕ} {b : ℝ},
  2 ≤ k →
    0 ≤ b →
      b < ↑k / √(8 * ↑(k ⌈/⌉ 2)) →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ↑n ^ b < ↑(OAI.Computability.VPVNP.circuitSize (TensorFrontier.Clique.poly F n k))
```

479 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.recognition"></a>

### [`Results.recognition`](../TensorFrontier/ArithmeticResults.lean#L136)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F}
  (m : TensorFrontier.Model),
  (P.Total ∨
      (∃ δ, 0 < δ ∧ ∀ (n : ℕ) (i : P.T n), ↑(max (P.G n i).l (P.G n i).r) ≤ (1 - δ) * ↑n) ∨
        ∀ (n : ℕ), TensorFrontier.Hom.NoCancellation (P.c n)) →
    OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
      OAI.Computability.VPVNP.PolynomiallyBounded P.count →
        (P.Easy m ↔ P.Bounded m) ∧
          (P.BorderEasy m ↔ P.Bounded m) ∧
            (P.ComponentsEasy m ↔ P.Bounded m) ∧
              (TensorFrontier.Hom.Sym.Symmetric m P.poly ↔ P.Bounded m) ∧
                (TensorFrontier.Hom.Sym.RigidSymmetric m P.poly ↔ P.Bounded m)
```

2566 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E009](DEPENDENCIES.md#e009) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.rigid_symmetry"></a>

### [`Results.rigid_symmetry`](../TensorFrontier/ArithmeticResults.lean#L104)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F}
  (m : TensorFrontier.Model),
  P.Total →
    OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
      OAI.Computability.VPVNP.PolynomiallyBounded P.count →
        (TensorFrontier.Hom.Sym.RigidSymmetric m P.poly ↔ P.Easy m) ∧
          (TensorFrontier.Hom.Sym.RigidSymmetric m P.poly ↔ P.BorderEasy m)
```

2509 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.robust_clique"></a>

### [`Results.robust_clique`](../TensorFrontier/ArithmeticResults.lean#L27)

```lean
∀ (F : Type) [inst : Field F] {k r : ℕ} {h b : ℝ},
  2 ≤ r →
    r ≤ k → 0 < h → 0 ≤ b → b < h / √(8 * ↑(k ⌈/⌉ r)) → TensorFrontier.Robust.Lower F k r h b
```

406 local declarations including the result. External theorems [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.separation_by_triangles"></a>

### [`Results.separation_by_triangles`](../TensorFrontier/ArithmeticResults.lean#L53)

```lean
∀ (F : Type) [inst : Field F], TensorFrontier.Param.VFPT F ⊂ TensorFrontier.Param.VW F 1
```

564 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E027](DEPENDENCIES.md#e027) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.signed"></a>

### [`Results.signed`](../TensorFrontier/ArithmeticResults.lean#L94)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F}
  (m : TensorFrontier.Model),
  P.Total →
    OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
      OAI.Computability.VPVNP.PolynomiallyBounded P.count →
        (P.Easy m ↔ P.Bounded m) ∧ (P.BorderEasy m ↔ P.Bounded m)
```

1887 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.signed_components"></a>

### [`Results.signed_components`](../TensorFrontier/ArithmeticResults.lean#L110)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F}
  (m : TensorFrontier.Model),
  P.Total →
    OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
      OAI.Computability.VPVNP.PolynomiallyBounded P.count → (P.ComponentsEasy m ↔ P.Bounded m)
```

1907 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E009](DEPENDENCIES.md#e009) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.signed_slack"></a>

### [`Results.signed_slack`](../TensorFrontier/ArithmeticResults.lean#L120)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F} {δ : ℝ}
  (m : TensorFrontier.Model),
  0 < δ →
    (∀ (n : ℕ) (i : P.T n), ↑(max (P.G n i).l (P.G n i).r) ≤ (1 - δ) * ↑n) →
      OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
        OAI.Computability.VPVNP.PolynomiallyBounded P.count → P.Classification m
```

1879 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.single"></a>

### [`Results.single`](../TensorFrontier/ArithmeticResults.lean#L82)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (P : ℕ → TensorFrontier.Hom.Pattern)
  (m : TensorFrontier.Model),
  (OAI.Computability.VPVNP.PolynomiallyBounded fun n => (P n).deg) →
    (TensorFrontier.Hom.Single.Exact F P m ↔ TensorFrontier.Hom.Single.Bounded P m) ∧
      (TensorFrontier.Hom.Single.Border F P m ↔ TensorFrontier.Hom.Single.Bounded P m)
```

1659 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.single_orbits"></a>

### [`Results.single_orbits`](../TensorFrontier/ArithmeticResults.lean#L151)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (P : ℕ → TensorFrontier.Hom.Pattern)
  (m : TensorFrontier.Model),
  (OAI.Computability.VPVNP.PolynomiallyBounded fun n => (P n).deg) →
    ((TensorFrontier.Hom.Sym.Symmetric m fun n => (P n).polynomial F n) ↔
        TensorFrontier.Hom.Single.Exact F P m) ∧
      ((TensorFrontier.Hom.Sym.Symmetric m fun n => (P n).polynomial F n) ↔
        TensorFrontier.Hom.Single.Border F P m)
```

2212 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.single_symmetry"></a>

### [`Results.single_symmetry`](../TensorFrontier/ArithmeticResults.lean#L88)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (P : ℕ → TensorFrontier.Hom.Pattern)
  (m : TensorFrontier.Model),
  (OAI.Computability.VPVNP.PolynomiallyBounded fun n => (P n).deg) →
    ((TensorFrontier.Hom.Sym.RigidSymmetric m fun n => (P n).polynomial F n) ↔
        TensorFrontier.Hom.Single.Exact F P m) ∧
      ((TensorFrontier.Hom.Sym.RigidSymmetric m fun n => (P n).polynomial F n) ↔
        TensorFrontier.Hom.Single.Border F P m)
```

2278 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.subgraph_classification"></a>

### [`Results.subgraph_classification`](../TensorFrontier/ArithmeticResults.lean#L65)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {I : Type} {P : TensorFrontier.Hom.Inj.Family I}
  {c : I → F} (M : TensorFrontier.Model),
  P.PowerGap → (∀ (i : I), c i ≠ 0) → (P.Exact c M ↔ P.Bounded) ∧ (P.Border c M ↔ P.Bounded)
```

907 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.subgraph_lower"></a>

### [`Results.subgraph_lower`](../TensorFrontier/ArithmeticResults.lean#L58)

```lean
∀ (F : Type) [inst : Field F] [CharZero F] (p a b : ℕ),
  ∃ K N,
    ∀ g ≥ N,
      ∀ (n m : ℕ) (G : TensorFrontier.Hom.Pattern) (c : F),
        c ≠ 0 →
          TensorFrontier.Hom.Inj.Simple G →
            G.l + g ≤ n →
              G.r + g ≤ m →
                n + m ≤ g ^ p →
                  TensorFrontier.Hom.Inj.Matching G K →
                    ¬TensorFrontier.Model.circuit.border G.deg (a * (n + m) ^ b)
                        (MvPolynomial.C c * TensorFrontier.Hom.Inj.poly G F n m)
```

787 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E055](DEPENDENCIES.md#e055) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.symmetry"></a>

### [`Results.symmetry`](../TensorFrontier/ArithmeticResults.lean#L99)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F}
  (m : TensorFrontier.Model),
  P.Total →
    OAI.Computability.VPVNP.PolynomiallyBounded P.degree →
      OAI.Computability.VPVNP.PolynomiallyBounded P.count →
        (TensorFrontier.Hom.Sym.Symmetric m P.poly ↔ P.Easy m) ∧
          (TensorFrontier.Hom.Sym.Symmetric m P.poly ↔ P.BorderEasy m)
```

2444 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E013](DEPENDENCIES.md#e013) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E031](DEPENDENCIES.md#e031) [E032](DEPENDENCIES.md#e032) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E036](DEPENDENCIES.md#e036) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E066](DEPENDENCIES.md#e066) [E067](DEPENDENCIES.md#e067) [E068](DEPENDENCIES.md#e068) [E069](DEPENDENCIES.md#e069) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.uncolored"></a>

### [`Results.uncolored`](../TensorFrontier/ArithmeticResults.lean#L32)

```lean
∀ (F : Type) [inst : Field F] {k r : ℕ} {h b : ℝ},
  2 ≤ r →
    r ≤ k →
      0 ≤ b → b < h / √(8 * ↑(k ⌈/⌉ r)) → ∀ (A : ℕ), TensorFrontier.Rainbow.Lower F k r A h b
```

446 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.unlimited_lists"></a>

### [`Results.unlimited_lists`](../TensorFrontier/ArithmeticResults.lean#L131)

```lean
∀ {F : Type} [inst : Field F] [CharZero F] {P : TensorFrontier.Hom.Signed F} {δ : ℝ}
  (m : TensorFrontier.Model),
  0 < δ →
    (∀ (n : ℕ) (i : P.T n), ↑(max (P.G n i).l (P.G n i).r) ≤ (1 - δ) * ↑n) →
      OAI.Computability.VPVNP.PolynomiallyBounded P.degree → P.BorderEasy m → P.Bounded m
```

1770 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E014](DEPENDENCIES.md#e014) [E015](DEPENDENCIES.md#e015) [E016](DEPENDENCIES.md#e016) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E023](DEPENDENCIES.md#e023) [E025](DEPENDENCIES.md#e025) [E026](DEPENDENCIES.md#e026) [E028](DEPENDENCIES.md#e028) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E045](DEPENDENCIES.md#e045) [E046](DEPENDENCIES.md#e046) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E049](DEPENDENCIES.md#e049) [E050](DEPENDENCIES.md#e050) [E051](DEPENDENCIES.md#e051) [E052](DEPENDENCIES.md#e052) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E060](DEPENDENCIES.md#e060) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E076](DEPENDENCIES.md#e076) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E085](DEPENDENCIES.md#e085) [E086](DEPENDENCIES.md#e086) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E093](DEPENDENCIES.md#e093) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.vertex_edge"></a>

### [`Results.vertex_edge`](../TensorFrontier/ArithmeticResults.lean#L37)

```lean
∀ (F : Type) [inst : Field F] {k : ℕ} {h b : ℝ},
  2 ≤ k →
    0 ≤ b → b < h / √(8 * ↑(k ⌈/⌉ 2)) → ∀ (A : ℕ), TensorFrontier.Rainbow.VertexLower F k A h b
```

471 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E030](DEPENDENCIES.md#e030) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E056](DEPENDENCIES.md#e056) [E059](DEPENDENCIES.md#e059) [E061](DEPENDENCIES.md#e061) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.vfpt_lt_vw1"></a>

### [`Results.vfpt_lt_vw1`](../TensorFrontier/ArithmeticResults.lean#L21)

```lean
∀ (F : Type) [inst : Field F], TensorFrontier.Param.VFPT F ⊂ TensorFrontier.Param.VW F 1
```

307 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E027](DEPENDENCIES.md#e027) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-results.vfptdeg_lt_vwdeg1"></a>

### [`Results.vfptdeg_lt_vwdeg1`](../TensorFrontier/ArithmeticResults.lean#L24)

```lean
∀ (F : Type) [inst : Field F], TensorFrontier.Param.VFPTdeg F ⊂ TensorFrontier.Param.VWdeg F 1
```

321 local declarations including the result. External theorems [E007](DEPENDENCIES.md#e007) [E017](DEPENDENCIES.md#e017) [E018](DEPENDENCIES.md#e018) [E019](DEPENDENCIES.md#e019) [E020](DEPENDENCIES.md#e020) [E021](DEPENDENCIES.md#e021) [E022](DEPENDENCIES.md#e022) [E023](DEPENDENCIES.md#e023) [E024](DEPENDENCIES.md#e024) [E027](DEPENDENCIES.md#e027) [E029](DEPENDENCIES.md#e029) [E030](DEPENDENCIES.md#e030) [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E042](DEPENDENCIES.md#e042) [E044](DEPENDENCIES.md#e044) [E047](DEPENDENCIES.md#e047) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E055](DEPENDENCIES.md#e055) [E056](DEPENDENCIES.md#e056) [E057](DEPENDENCIES.md#e057) [E058](DEPENDENCIES.md#e058) [E059](DEPENDENCIES.md#e059) [E060](DEPENDENCIES.md#e060) [E061](DEPENDENCIES.md#e061) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E070](DEPENDENCIES.md#e070) [E071](DEPENDENCIES.md#e071) [E072](DEPENDENCIES.md#e072) [E073](DEPENDENCIES.md#e073) [E074](DEPENDENCIES.md#e074) [E075](DEPENDENCIES.md#e075) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E080](DEPENDENCIES.md#e080) [E081](DEPENDENCIES.md#e081) [E082](DEPENDENCIES.md#e082) [E083](DEPENDENCIES.md#e083) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E093](DEPENDENCIES.md#e093) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E097](DEPENDENCIES.md#e097) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="section-robust"></a>

## Robust

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Robust.Inputs.border_bound`](#theorem-robust.inputs.border_bound) | theorem | Core | [InputBudget.lean#L70](../TensorFrontier/InputBudget.lean#L70) |
| [`Robust.Lower.exact`](#theorem-robust.lower.exact) | theorem | Core | [RobustClique.lean#L56](../TensorFrontier/RobustClique.lean#L56) |
| [`Robust.Placement.balance`](#theorem-robust.placement.balance) | theorem | Core | [WireBlocks.lean#L70](../TensorFrontier/WireBlocks.lean#L70) |
| [`Robust.Placement.bundle_price`](#theorem-robust.placement.bundle_price) | theorem | Core | [BundlePrice.lean#L51](../TensorFrontier/BundlePrice.lean#L51) |
| [`Robust.Placement.demands`](#theorem-robust.placement.demands) | theorem | Core | [BundlePrice.lean#L46](../TensorFrontier/BundlePrice.lean#L46) |
| [`Robust.Tables.closure`](#theorem-robust.tables.closure) | theorem | Core | [TripleRank.lean#L113](../TensorFrontier/TripleRank.lean#L113) |
| [`Robust.WireTest.full`](#theorem-robust.wiretest.full) | theorem | Core | [WireTags.lean#L38](../TensorFrontier/WireTags.lean#L38) |
| [`Robust.antipodal`](#theorem-robust.antipodal) | theorem | Core | [Antipodal.lean#L22](../TensorFrontier/Antipodal.lean#L22) |
| [`Robust.boxes`](#theorem-robust.boxes) | theorem | Mathlib only | [Boxes.lean#L43](../TensorFrontier/Boxes.lean#L43) |
| [`Robust.decode`](#theorem-robust.decode) | theorem | Core | [Decode.lean#L34](../TensorFrontier/Decode.lean#L34) |
| [`Robust.fixed_bundle`](#theorem-robust.fixed_bundle) | theorem | Core | [BoxPrice.lean#L54](../TensorFrontier/BoxPrice.lean#L54) |
| [`Robust.full_support`](#theorem-robust.full_support) | theorem | Core | [RobustClique.lean#L68](../TensorFrontier/RobustClique.lean#L68) |
| [`Robust.robust`](#theorem-robust.robust) | theorem | Core | [RobustClique.lean#L41](../TensorFrontier/RobustClique.lean#L41) |
| [`Robust.three_load`](#theorem-robust.three_load) | theorem | Mathlib only | [ForceTriangle.lean#L57](../TensorFrontier/ForceTriangle.lean#L57) |
| [`Robust.total_price`](#theorem-robust.total_price) | theorem | Core | [Antipodal.lean#L63](../TensorFrontier/Antipodal.lean#L63) |
| [`Robust.uniform`](#theorem-robust.uniform) | theorem | Core | [BoxUniform.lean#L59](../TensorFrontier/BoxUniform.lean#L59) |
| [`Robust.variance_lower`](#theorem-robust.variance_lower) | theorem | Mathlib only | [ForceVariance.lean#L71](../TensorFrontier/ForceVariance.lean#L71) |

<a id="theorem-robust.inputs.border_bound"></a>

### [`Robust.Inputs.border_bound`](../TensorFrontier/InputBudget.lean#L70)

```lean
∀ {s d : ℕ} {K σ : Type} [inst : Field K] {J : Type} [inst_1 : Fintype J] (v : J ↪ σ)
  (m : J → OAI.Computability.BorderVNP.DegreeMonomial σ d),
  (∀ (i : J), v i ∈ (↑(m i)).support) →
    ∀ (p : MvPolynomial σ K),
      (∀ (i : J), OAI.Computability.BorderVNP.coeffVector d p (m i) ≠ 0) →
        OAI.Computability.BorderVNP.coeffVector d p ∈
            OAI.Hierarchy.degreeModelClosure
              (fun u f => OAI.Computability.VPVNP.circuitSize f ≤ u) d s →
          Fintype.card J ≤ 2 * s + 1
```

8 local declarations including the result. External theorems [E028](DEPENDENCIES.md#e028)

<a id="theorem-robust.lower.exact"></a>

### [`Robust.Lower.exact`](../TensorFrontier/RobustClique.lean#L56)

```lean
∀ {k r : ℕ} {F : Type} [inst : Field F] {b H' : ℝ},
  TensorFrontier.Robust.Lower F k r H' b →
    ∃ N,
      ∀ q ≥ N,
        ∀ (w : TensorFrontier.Robust.Word k q → F),
          ↑q ^ H' ≤ ↑(TensorFrontier.Robust.support w).card →
            ↑q ^ b < ↑(OAI.Computability.VPVNP.circuitSize (TensorFrontier.Robust.polynomial r w))
```

20 local declarations including the result. External theorems [E029](DEPENDENCIES.md#e029) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095)

<a id="theorem-robust.placement.balance"></a>

### [`Robust.Placement.balance`](../TensorFrontier/WireBlocks.lean#L70)

```lean
∀ {A D : Type} [inst : Fintype A] [inst_1 : Fintype D] [inst_2 : DecidableEq D] {c : ℕ} {a : ℝ}
  [inst_3 : DecidableEq A] (h : 2 * a ^ 2 < 1) (b : A → D) (u : D) (χ : D → Fin 3) (j : Fin 3),
  (TensorFrontier.Robust.Placement.block (TensorFrontier.Robust.Placement.Edges A c) u)
      (TensorFrontier.Robust.gather (fun i => χ (b (TensorFrontier.Robust.Placement.tail i)))
        (⇑(TensorFrontier.Robust.Placement.sites h b c)) j) =
    2 * ↑c * a * ↑(TensorFrontier.Robust.Placement.countAt b u) *
      (↑(Fintype.card A) * TensorFrontier.Robust.Placement.bit j (χ u) -
        ↑(TensorFrontier.Robust.Placement.countAt (χ ∘ b) j))
```

33 local declarations including the result. No tracked external theorem.

<a id="theorem-robust.placement.bundle_price"></a>

### [`Robust.Placement.bundle_price`](../TensorFrontier/BundlePrice.lean#L51)

```lean
∀ {A D H : Type} [inst : Fintype A] [inst_1 : Fintype D] [inst_2 : DecidableEq D] {c : ℕ} {a : ℝ}
  [inst_3 : Fintype H] [DecidableEq H] [Nonempty A] [Nonempty D] [DecidableEq A] {F : Type}
  [inst_8 : Field F],
  TensorFrontier.State.EuclideanInput F →
    2 * a ^ 2 < 1 →
      0 < a →
        0 < c →
          ∀ {b : A → D},
            TensorFrontier.Robust.Placement.Small b →
              ∀ (δ : D ↪ H),
                ∃ C,
                  ∀ {σ : Type} [Finite σ] {s t : ℕ}
                    (Y :
                      TensorFrontier.Robust.Tables (AlgebraicClosure F) σ
                        (TensorFrontier.Robust.Placement.owner b δ) t)
                    (p : MvPolynomial σ (AlgebraicClosure F)),
                    2 ≤ t →
                      TensorFrontier.State.FullOn Finset.univ (Y.part Finset.univ p) →
                        OAI.Computability.BorderVNP.coeffVector (Fintype.card H) p ∈
                            OAI.Hierarchy.degreeModelClosure
                              (fun u f => OAI.Computability.VPVNP.circuitSize f ≤ u)
                              (Fintype.card H) s →
                          TensorFrontier.Robust.Placement.scale b c a / 2 * Real.logb 2 ↑t ≤
                            Real.logb 2 ↑s + C * √(Real.logb 2 ↑t)
```

173 local declarations including the result. External theorems [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E096](DEPENDENCIES.md#e096) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-robust.placement.demands"></a>

### [`Robust.Placement.demands`](../TensorFrontier/BundlePrice.lean#L46)

```lean
∀ {A D H : Type} [inst : Fintype A] [inst_1 : Fintype D] [inst_2 : DecidableEq D] {c : ℕ} {a : ℝ}
  [inst_3 : Fintype H] [inst_4 : DecidableEq H] [Nonempty A] [Nonempty D] [inst_7 : DecidableEq A]
  (h : 2 * a ^ 2 < 1) (b : A → D) (δ : D ↪ H),
  TensorFrontier.Robust.Demands (⇑(TensorFrontier.Robust.Placement.sites h b c))
    (TensorFrontier.Robust.Placement.owner b δ)
    (TensorFrontier.Robust.Placement.push δ (TensorFrontier.Robust.Placement.mass b))
    (TensorFrontier.Robust.Placement.scale b c a)
```

54 local declarations including the result. No tracked external theorem.

<a id="theorem-robust.tables.closure"></a>

### [`Robust.Tables.closure`](../TensorFrontier/TripleRank.lean#L113)

```lean
∀ {K I H σ : Type} [inst : Field K] {t s : ℕ} {o : I → H} {p : MvPolynomial σ K}
  [inst_1 : DecidableEq H] {v : H → ℝ} [inst_2 : Fintype H]
  (A : TensorFrontier.Robust.Tables K σ o t) [Finite σ],
  0 < t →
    (∀ (i : H), v i ≤ 1 / 2) →
      TensorFrontier.Robust.weight v Finset.univ = 1 →
        OAI.Computability.BorderVNP.coeffVector (Fintype.card H) p ∈
            OAI.Hierarchy.degreeModelClosure
              (fun u f => OAI.Computability.VPVNP.circuitSize f ≤ u) (Fintype.card H) s →
          A.part Finset.univ p ∈
            OAI.Computability.BorderVNP.imageClosure
              ((fun Y => ∑ j, Y j) '' TensorFrontier.Robust.terms v o s)
```

74 local declarations including the result. External theorems [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043)

<a id="theorem-robust.wiretest.full"></a>

### [`Robust.WireTest.full`](../TensorFrontier/WireTags.lean#L38)

```lean
∀ {k q t r : ℕ} {K : Type} [inst : Field K] {E : Type} {v : E × Bool → Fin k}
  {o : E × Bool → TensorFrontier.Robust.Slot k r} {read : E × Bool → Fin q → Fin t}
  {w : TensorFrontier.Robust.Word k q → K} [Infinite K] [inst_2 : Fintype E],
  2 ≤ r →
    r ≤ k →
      (∀ (i : E × Bool), v i ∈ ↑(o i)) →
        TensorFrontier.Robust.Decodes (TensorFrontier.Robust.support w) v read →
          ∃ Y,
            TensorFrontier.State.FullOn Finset.univ
              (Y.part Finset.univ (TensorFrontier.Robust.polynomial r w))
```

42 local declarations including the result. External theorems [E008](DEPENDENCIES.md#e008) [E035](DEPENDENCIES.md#e035) [E039](DEPENDENCIES.md#e039) [E044](DEPENDENCIES.md#e044)

<a id="theorem-robust.antipodal"></a>

### [`Robust.antipodal`](../TensorFrontier/Antipodal.lean#L22)

```lean
∀ {K : Type} [inst : Field K] {d t : ℕ} {E : Type} [inst_1 : Fintype E] [Nonempty E]
  (P : OAI.Hierarchy.HomogeneousFlat K d),
  TensorFrontier.State.CopyLaw P.prices →
    ∀ (x : E × Bool ↪ TensorFrontier.Robust.Space d),
      (∀ (i : E × Bool), ‖x i‖ = 1) →
        (∀ (e : E), x (e, true) = -x (e, false)) →
          0 < t →
            ∀ (T : TensorFrontier.Robust.Values K (E × Bool) t),
              TensorFrontier.State.FullOn Finset.univ T →
                P.prices.price (OAI.Hierarchy.ForceSelection.raw T) ⇑x =
                  ∑ x, Real.logb 2 ↑(Fintype.card (Fin t))
```

15 local declarations including the result. External theorems [E088](DEPENDENCIES.md#e088) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-robust.boxes"></a>

### [`Robust.boxes`](../TensorFrontier/Boxes.lean#L43)

```lean
∀ {k q Q L : ℕ} {A : Finset (TensorFrontier.Robust.Word k q)},
  A.Nonempty →
    L + 2 ≤ Q →
      q ≤ Q ^ (L + 1) →
        Q ^ ((k + 1) * (L + 1)) < 2 ^ Q →
          ∃ a,
            (∀ (i : Fin k), a i ≤ L + 1) ∧
              A.card ≤ Q ^ (∑ i, a i + 3 * k) ∧ TensorFrontier.Robust.Covers A Q a
```

29 local declarations including the result. No tracked external theorem.

<a id="theorem-robust.decode"></a>

### [`Robust.decode`](../TensorFrontier/Decode.lean#L34)

```lean
∀ {k q t c W : ℕ} {A : Finset (TensorFrontier.Robust.Word k q)} {a : Fin k → ℕ},
  0 < t →
    W = 2 * c * Fintype.card (TensorFrontier.Robust.Atom a) →
      TensorFrontier.Robust.Covers A (t ^ W) a →
        ∃ read, TensorFrontier.Robust.Decodes A TensorFrontier.Robust.vertex read
```

13 local declarations including the result. No tracked external theorem.

<a id="theorem-robust.fixed_bundle"></a>

### [`Robust.fixed_bundle`](../TensorFrontier/BoxPrice.lean#L54)

```lean
∀ {k r c W : ℕ} {F : Type} [inst : Field F] {a : Fin k → ℕ} {γ : ℝ},
  TensorFrontier.State.EuclideanInput F →
    2 ≤ r →
      r ≤ k →
        0 < c →
          0 < Fintype.card (TensorFrontier.Robust.Atom a) →
            0 < γ →
              8 * ↑(TensorFrontier.Robust.blocks k r) * γ ^ 2 < 1 →
                W = 2 * c * Fintype.card (TensorFrontier.Robust.Atom a) →
                  ∃ C,
                    ∀ {q t s : ℕ} {w : TensorFrontier.Robust.Word k q → AlgebraicClosure F},
                      2 ≤ t →
                        TensorFrontier.Robust.Covers (TensorFrontier.Robust.support w) (t ^ W) a →
                          TensorFrontier.Robust.Budget r s w →
                            γ * ↑(Fintype.card (TensorFrontier.Robust.Atom a)) * ↑W *
                                Real.logb 2 ↑t ≤
                              Real.logb 2 ↑(2 * s + 1) + C * √(Real.logb 2 ↑t)
```

261 local declarations including the result. External theorems [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E096](DEPENDENCIES.md#e096) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-robust.full_support"></a>

### [`Robust.full_support`](../TensorFrontier/RobustClique.lean#L68)

```lean
∀ {k r : ℕ} {F : Type} [inst : Field F] {b : ℝ},
  TensorFrontier.Flats F →
    2 ≤ r →
      r ≤ k →
        0 ≤ b →
          b < ↑k / √(8 * ↑(k ⌈/⌉ r)) →
            ∃ N,
              ∀ q ≥ N,
                ∀ (w : TensorFrontier.Robust.Word k q → F),
                  (∀ (x : TensorFrontier.Robust.Word k q), w x ≠ 0) →
                    ↑q ^ b <
                      ↑(OAI.Computability.VPVNP.circuitSize
                          (TensorFrontier.Robust.polynomial r w))
```

409 local declarations including the result. External theorems [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E029](DEPENDENCIES.md#e029) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E092](DEPENDENCIES.md#e092) [E094](DEPENDENCIES.md#e094) [E095](DEPENDENCIES.md#e095) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-robust.robust"></a>

### [`Robust.robust`](../TensorFrontier/RobustClique.lean#L41)

```lean
∀ {k r : ℕ} {F : Type} [inst : Field F] {b H' : ℝ},
  TensorFrontier.Flats F →
    2 ≤ r →
      r ≤ k → 0 < H' → 0 ≤ b → b < H' / √(8 * ↑(k ⌈/⌉ r)) → TensorFrontier.Robust.Lower F k r H' b
```

404 local declarations including the result. External theorems [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E091](DEPENDENCIES.md#e091) [E096](DEPENDENCIES.md#e096) [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E147](DEPENDENCIES.md#e147) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E206](DEPENDENCIES.md#e206) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-robust.three_load"></a>

### [`Robust.three_load`](../TensorFrontier/ForceTriangle.lean#L57)

```lean
∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {L : ℝ}
  (f : Fin 3 → E) {M : ℝ},
  TensorFrontier.Robust.Tests f M →
    ∑ i, f i = 0 →
      ∀ (m : Fin 3 → ℝ),
        (∀ (i : Fin 3), m i ≤ 1 / 2) →
          ∑ i, m i = 1 → 0 < L → (∀ (i : Fin 3), L ^ 2 * m i * (1 - m i) ≤ ‖f i‖ ^ 2) → L / 4 ≤ M
```

14 local declarations including the result. No tracked external theorem.

<a id="theorem-robust.total_price"></a>

### [`Robust.total_price`](../TensorFrontier/Antipodal.lean#L63)

```lean
∀ {K I H : Type} [inst : Field K] [inst_1 : Fintype I] {s d t : ℕ} {L : ℝ} [inst_2 : Fintype H]
  [inst_3 : DecidableEq H] {o : I → H} {v : H → ℝ} [Nonempty I] [DecidableEq I]
  (P : OAI.Hierarchy.HomogeneousFlat K d) (x : I → TensorFrontier.Robust.Space d),
  (∀ (i : I), ‖x i‖ = 1) →
    ∑ i, x i = 0 →
      TensorFrontier.Robust.weight v Finset.univ = 1 →
        TensorFrontier.Robust.Demands x o v L →
          0 < L →
            2 ≤ t →
              ∀ {T : TensorFrontier.Robust.Values K I t},
                T ≠ 0 →
                  P.prices.price (OAI.Hierarchy.ForceSelection.raw T) x =
                      ∑ x, Real.logb 2 ↑(Fintype.card (Fin t)) →
                    T ∈
                        OAI.LinearAlgebra.SpectralBooks.affineZariskiClosure
                          ((fun Y => ∑ j, Y j) '' TensorFrontier.Robust.terms v o s) →
                      L / 2 * Real.logb 2 ↑t ≤
                        Real.logb 2 ↑s + TensorFrontier.Robust.loss P x v * √(Real.logb 2 ↑t)
```

43 local declarations including the result. External theorems [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E096](DEPENDENCIES.md#e096) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E201](DEPENDENCIES.md#e201)

<a id="theorem-robust.uniform"></a>

### [`Robust.uniform`](../TensorFrontier/BoxUniform.lean#L59)

```lean
∀ {k r : ℕ} {F : Type} [inst : Field F] {γ : ℝ},
  TensorFrontier.State.EuclideanInput F →
    2 ≤ r →
      r ≤ k →
        0 < γ →
          8 * ↑(TensorFrontier.Robust.blocks k r) * γ ^ 2 < 1 →
            ∀ (L : ℕ),
              ∃ C,
                ∀ (a : Fin k → ℕ),
                  (∀ (i : Fin k), a i ≤ L + 1) →
                    TensorFrontier.Robust.Estimate F r (TensorFrontier.Robust.multiplier k L) γ a
                      C
```

269 local declarations including the result. External theorems [E008](DEPENDENCIES.md#e008) [E010](DEPENDENCIES.md#e010) [E011](DEPENDENCIES.md#e011) [E012](DEPENDENCIES.md#e012) [E028](DEPENDENCIES.md#e028) [E035](DEPENDENCIES.md#e035) [E037](DEPENDENCIES.md#e037) [E038](DEPENDENCIES.md#e038) [E039](DEPENDENCIES.md#e039) [E040](DEPENDENCIES.md#e040) [E041](DEPENDENCIES.md#e041) [E043](DEPENDENCIES.md#e043) [E044](DEPENDENCIES.md#e044) [E062](DEPENDENCIES.md#e062) [E064](DEPENDENCIES.md#e064) [E088](DEPENDENCIES.md#e088) [E096](DEPENDENCIES.md#e096) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E194](DEPENDENCIES.md#e194) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-robust.variance_lower"></a>

### [`Robust.variance_lower`](../TensorFrontier/ForceVariance.lean#L71)

```lean
∀ {E : Type} [inst : NormedAddCommGroup E] {p q r L : ℝ} (x y : E),
  p ≤ 1 / 2 →
    q ≤ 1 / 2 →
      r ≤ 1 / 2 →
        p + q + r = 1 →
          L ^ 2 * r * (1 - r) ≤ ‖x‖ ^ 2 →
            L ^ 2 * q * (1 - q) ≤ ‖y‖ ^ 2 →
              L ^ 2 * p * (1 - p) ≤ ‖x - y‖ ^ 2 →
                L ^ 2 / 16 ≤
                  TensorFrontier.Robust.variance ((1 - q) / 2) ((1 - r) / 2) ((1 - p) / 2) x y
```

3 local declarations including the result. No tracked external theorem.

<a id="section-route"></a>

## Route

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Route.Critical.sequence`](#theorem-route.critical.sequence) | theorem | Mathlib only | [Yardstick.lean#L57](../TensorFrontier/Yardstick.lean#L57) |
| [`Route.Transversal.choose_rows`](#theorem-route.transversal.choose_rows) | theorem | Mathlib only | [LevelSet.lean#L31](../TensorFrontier/LevelSet.lean#L31) |
| [`Route.menger`](#theorem-route.menger) | theorem | Mathlib only | [Menger.lean#L39](../TensorFrontier/Menger.lean#L39) |
| [`Route.reroute`](#theorem-route.reroute) | theorem | Mathlib only | [Reroute.lean#L45](../TensorFrontier/Reroute.lean#L45) |

<a id="theorem-route.critical.sequence"></a>

### [`Route.Critical.sequence`](../TensorFrontier/Yardstick.lean#L57)

```lean
∀ {V : Type} {E D : V → V → Prop} {U A B : Finset V} {h d : ℕ} {J : Type}
  {p : TensorFrontier.Route.Columns E U J} {g : TensorFrontier.Route.Rails D U A B h}
  {X : Finset J} {i : Fin h},
  TensorFrontier.Route.Critical p A B h D →
    (∀ j ∈ X, (g.row i).Hit (p.bag j)) →
      d * (2 * h) ≤ X.card →
        ∃ f,
          Function.Injective f ∧
            (∀ (j : Fin d), f j ∈ X) ∧
              ∀ (j l : Fin d), j < l → g.Ordered (p.bag (f j)) (p.bag (f l))
```

170 local declarations including the result. No tracked external theorem.

<a id="theorem-route.transversal.choose_rows"></a>

### [`Route.Transversal.choose_rows`](../TensorFrontier/LevelSet.lean#L31)

```lean
∀ {V : Type} {E : V → V → Prop} {n m : ℕ} (p : TensorFrontier.Route.Transversal E m),
  TensorFrontier.Route.Sym E → n * n < m → ∃ f, p.Admits f
```

78 local declarations including the result. No tracked external theorem.

<a id="theorem-route.menger"></a>

### [`Route.menger`](../TensorFrontier/Menger.lean#L39)

```lean
∀ {V : Type} {E : V → V → Prop} {U A B : Finset V} {k : ℕ},
  TensorFrontier.Route.Sym E →
    TensorFrontier.Route.Enough E U A B k → TensorFrontier.Route.Linked E U A B k
```

85 local declarations including the result. No tracked external theorem.

<a id="theorem-route.reroute"></a>

### [`Route.reroute`](../TensorFrontier/Reroute.lean#L45)

```lean
∀ {V : Type} {E : V → V → Prop} {U : Finset V} {d m : ℕ} {I : Type} {F G : I → Finset V}
  {X : Finset I} [Fintype V] [inst : Fintype I],
  TensorFrontier.Route.Sym E →
    0 < m →
      ¬Nonempty (TensorFrontier.Route.Crossing E m d) →
        (∀ i ∈ X,
            TensorFrontier.Route.Linked E U (F i) (G i)
              (TensorFrontier.Route.reserve I m d X.card)) →
          ∃ Y, TensorFrontier.Route.Routes E U F G X Y
```

253 local declarations including the result. No tracked external theorem.

<a id="section-sector"></a>

## Sector

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Sector.foot`](#theorem-sector.foot) | theorem | Core | [FootTest.lean#L65](../TensorFrontier/FootTest.lean#L65) |

<a id="theorem-sector.foot"></a>

### [`Sector.foot`](../TensorFrontier/FootTest.lean#L65)

```lean
∀ {F : Type u_1} [inst : Field F] {X : Type} [inst_1 : MetricSpace X] {x y z : X} {s : ℝ}
  (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices F X),
  OAI.HyperbolicObstruction.CATZero X →
    ∀ (g : TensorFrontier.Arc x y),
      0 < s →
        s < dist x y →
          0 < dist z (g.pt s) →
            (∀ v ∈ Set.Icc 0 (dist x y), dist z (g.pt s) ≤ dist z (g.pt v)) →
              TensorFrontier.Sector.tri P x y z ≤ 1 →
                TensorFrontier.Sector.tri P y x z ≤ 1 →
                  TensorFrontier.Wire.SideTest s (dist x y - s) (dist z (g.pt s)) (dist z x) ∧
                    TensorFrontier.Wire.SideTest (dist x y - s) s (dist z (g.pt s)) (dist z y)
```

38 local declarations including the result. External theorems [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E128](DEPENDENCIES.md#e128) [E190](DEPENDENCIES.md#e190) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E205](DEPENDENCIES.md#e205) [E210](DEPENDENCIES.md#e210) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216)

<a id="section-state"></a>

## State

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`State.all_flats`](#theorem-state.all_flats) | theorem | Full | [FlatExistence.lean#L14](../TensorFrontier/FlatExistence.lean#L14) |
| [`State.copy_law`](#theorem-state.copy_law) | theorem | Core | [CopyProof.lean#L19](../TensorFrontier/CopyProof.lean#L19) |
| [`State.euclidean_of_flats`](#theorem-state.euclidean_of_flats) | theorem | Core | [CopyProof.lean#L36](../TensorFrontier/CopyProof.lean#L36) |
| [`State.flats`](#theorem-state.flats) | theorem | Full | [FlatExistence.lean#L11](../TensorFrontier/FlatExistence.lean#L11) |
| [`State.full_price`](#theorem-state.full_price) | theorem | Core | [FullSupport.lean#L68](../TensorFrontier/FullSupport.lean#L68) |
| [`State.shared_lower`](#theorem-state.shared_lower) | theorem | Core | [Copy.lean#L67](../TensorFrontier/Copy.lean#L67) |
| [`State.witnesses`](#theorem-state.witnesses) | theorem | Core | [Witness.lean#L81](../TensorFrontier/Witness.lean#L81) |

<a id="theorem-state.all_flats"></a>

### [`State.all_flats`](../TensorFrontier/FlatExistence.lean#L14)

```lean
∀ (F : Type) [inst : Field F], TensorFrontier.Flats F
```

2 local declarations including the result. External theorems [E090](DEPENDENCIES.md#e090) [E097](DEPENDENCIES.md#e097)

<a id="theorem-state.copy_law"></a>

### [`State.copy_law`](../TensorFrontier/CopyProof.lean#L19)

```lean
∀ {K X : Type} [inst : Field K] [Infinite K] [inst_2 : MetricSpace X]
  (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X),
  TensorFrontier.State.CopyLaw P
```

58 local declarations including the result. External theorems [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-state.euclidean_of_flats"></a>

### [`State.euclidean_of_flats`](../TensorFrontier/CopyProof.lean#L36)

```lean
∀ {F : Type} [inst : Field F],
  OAI.Hierarchy.AllHomogeneousFlats (AlgebraicClosure F) → TensorFrontier.State.EuclideanInput F
```

60 local declarations including the result. External theorems [E129](DEPENDENCIES.md#e129) [E130](DEPENDENCIES.md#e130) [E131](DEPENDENCIES.md#e131) [E136](DEPENDENCIES.md#e136) [E137](DEPENDENCIES.md#e137) [E138](DEPENDENCIES.md#e138) [E139](DEPENDENCIES.md#e139) [E140](DEPENDENCIES.md#e140) [E141](DEPENDENCIES.md#e141) [E142](DEPENDENCIES.md#e142) [E149](DEPENDENCIES.md#e149) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E171](DEPENDENCIES.md#e171) [E172](DEPENDENCIES.md#e172) [E173](DEPENDENCIES.md#e173) [E177](DEPENDENCIES.md#e177) [E179](DEPENDENCIES.md#e179) [E180](DEPENDENCIES.md#e180) [E181](DEPENDENCIES.md#e181) [E193](DEPENDENCIES.md#e193) [E198](DEPENDENCIES.md#e198) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E202](DEPENDENCIES.md#e202) [E209](DEPENDENCIES.md#e209) [E211](DEPENDENCIES.md#e211)

<a id="theorem-state.flats"></a>

### [`State.flats`](../TensorFrontier/FlatExistence.lean#L11)

```lean
∀ (F : Type) [inst : Field F], OAI.Hierarchy.AllHomogeneousFlats F
```

1 local declarations including the result. External theorems [E090](DEPENDENCIES.md#e090) [E091](DEPENDENCIES.md#e091) [E097](DEPENDENCIES.md#e097)

<a id="theorem-state.full_price"></a>

### [`State.full_price`](../TensorFrontier/FullSupport.lean#L68)

```lean
∀ {F : Type} [inst : Field F] {q : ℕ} (G : OAI.Hierarchy.IncidenceGraph) [Nonempty G.E]
  (P : OAI.Hierarchy.HomogeneousFlat F (Fintype.card G.E)),
  TensorFrontier.State.CopyLaw P.prices →
    0 < q →
      ∀ (T : (G.E × Bool → Fin q) → F),
        TensorFrontier.State.FullOn Finset.univ T →
          P.prices.price (TensorFrontier.State.array T) G.orthogonalSite = ∑ x, Real.logb 2 ↑q
```

14 local declarations including the result. External theorems [E079](DEPENDENCIES.md#e079) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="theorem-state.shared_lower"></a>

### [`State.shared_lower`](../TensorFrontier/Copy.lean#L67)

```lean
∀ {F X : Type} [inst : Field F] [inst_1 : MetricSpace X] {I : Type} [inst_2 : Fintype I]
  [Nontrivial I] (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices F X) (x : I ↪ X),
  TensorFrontier.State.CopyLaw P →
    ∀ {q : ℕ},
      0 < q →
        ∀ (T : (I → Fin q) → F),
          T ≠ 0 →
            ∀ (a b : I),
              a ≠ b →
                (∀ (y : I → Fin q), T y ≠ 0 → y a = y b) →
                  (∀ (j : Fin q), TensorFrontier.State.slice T a j ≠ 0) →
                    ∀ (L : ℝ),
                      (∀ (j : Fin q),
                          L ≤
                            P.price
                              (TensorFrontier.State.array (TensorFrontier.State.slice T a j))
                              ⇑x) →
                        L + dist (x a) (x b) * Real.logb 2 ↑q ≤
                          P.price (TensorFrontier.State.array T) ⇑x
```

6 local declarations including the result. External theorems [E147](DEPENDENCIES.md#e147) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201)

<a id="theorem-state.witnesses"></a>

### [`State.witnesses`](../TensorFrontier/Witness.lean#L81)

```lean
∀ {F : Type} [inst : Field F],
  TensorFrontier.State.EuclideanInput F →
    ∀ (m : TensorFrontier.Model) (k : ℕ),
      ∃ G, TensorFrontier.State.Family m G ∧ TensorFrontier.State.Hard F m G k
```

66 local declarations including the result. External theorems [E033](DEPENDENCIES.md#e033) [E034](DEPENDENCIES.md#e034) [E048](DEPENDENCIES.md#e048) [E053](DEPENDENCIES.md#e053) [E054](DEPENDENCIES.md#e054) [E057](DEPENDENCIES.md#e057) [E063](DEPENDENCIES.md#e063) [E065](DEPENDENCIES.md#e065) [E072](DEPENDENCIES.md#e072) [E074](DEPENDENCIES.md#e074) [E077](DEPENDENCIES.md#e077) [E078](DEPENDENCIES.md#e078) [E079](DEPENDENCIES.md#e079) [E082](DEPENDENCIES.md#e082) [E084](DEPENDENCIES.md#e084) [E087](DEPENDENCIES.md#e087) [E088](DEPENDENCIES.md#e088) [E089](DEPENDENCIES.md#e089) [E093](DEPENDENCIES.md#e093) [E147](DEPENDENCIES.md#e147) [E190](DEPENDENCIES.md#e190) [E192](DEPENDENCIES.md#e192) [E193](DEPENDENCIES.md#e193) [E200](DEPENDENCIES.md#e200) [E201](DEPENDENCIES.md#e201) [E206](DEPENDENCIES.md#e206)

<a id="section-wire"></a>

## Wire

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`Wire.growth_of_plane`](#theorem-wire.growth_of_plane) | theorem | Core | [OddPlane.lean#L66](../TensorFrontier/OddPlane.lean#L66) |
| [`Wire.lower_every_field`](#theorem-wire.lower_every_field) | theorem | Plane | [PlaneExistence.lean#L17](../TensorFrontier/PlaneExistence.lean#L17) |
| [`Wire.odd_growth`](#theorem-wire.odd_growth) | theorem | Plane | [PlaneExistence.lean#L21](../TensorFrontier/PlaneExistence.lean#L21) |
| [`Wire.plane`](#theorem-wire.plane) | theorem | Plane | [PlaneExistence.lean#L14](../TensorFrontier/PlaneExistence.lean#L14) |
| [`Wire.problem_8_3`](#theorem-wire.problem_8_3) | theorem | Plane | [PlaneExistence.lean#L29](../TensorFrontier/PlaneExistence.lean#L29) |
| [`Wire.theta`](#theorem-wire.theta) | theorem | Plane | [PlaneExistence.lean#L43](../TensorFrontier/PlaneExistence.lean#L43) |
| [`Wire.uniform_upper`](#theorem-wire.uniform_upper) | theorem | Core | [OddUpper.lean#L77](../TensorFrontier/OddUpper.lean#L77) |

<a id="theorem-wire.growth_of_plane"></a>

### [`Wire.growth_of_plane`](../TensorFrontier/OddPlane.lean#L66)

```lean
∀ {ε : ℝ},
  0 < ε →
    ∃ M,
      ∀ (m : ℕ),
        M ≤ m →
          ∀ (F : Type u_1) [inst : Field F],
            OAI.Hierarchy.HasSpectralFlat F 2 →
              1 / 8 ≤ ↑m * (TensorFrontier.sigma F (2 * m + 1) - ↑m) ∧
                ↑m * (TensorFrontier.sigma F (2 * m + 1) - ↑m) ≤ 5 / 16 + ε
```

256 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E099](DEPENDENCIES.md#e099) [E100](DEPENDENCIES.md#e100) [E101](DEPENDENCIES.md#e101) [E102](DEPENDENCIES.md#e102) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E109](DEPENDENCIES.md#e109) [E110](DEPENDENCIES.md#e110) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E132](DEPENDENCIES.md#e132) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E143](DEPENDENCIES.md#e143) [E144](DEPENDENCIES.md#e144) [E145](DEPENDENCIES.md#e145) [E146](DEPENDENCIES.md#e146) [E148](DEPENDENCIES.md#e148) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E153](DEPENDENCIES.md#e153) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E156](DEPENDENCIES.md#e156) [E157](DEPENDENCIES.md#e157) [E158](DEPENDENCIES.md#e158) [E159](DEPENDENCIES.md#e159) [E160](DEPENDENCIES.md#e160) [E161](DEPENDENCIES.md#e161) [E162](DEPENDENCIES.md#e162) [E163](DEPENDENCIES.md#e163) [E164](DEPENDENCIES.md#e164) [E165](DEPENDENCIES.md#e165) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E170](DEPENDENCIES.md#e170) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E178](DEPENDENCIES.md#e178) [E182](DEPENDENCIES.md#e182) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E185](DEPENDENCIES.md#e185) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E188](DEPENDENCIES.md#e188) [E189](DEPENDENCIES.md#e189) [E190](DEPENDENCIES.md#e190) [E191](DEPENDENCIES.md#e191) [E194](DEPENDENCIES.md#e194) [E195](DEPENDENCIES.md#e195) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E204](DEPENDENCIES.md#e204) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E207](DEPENDENCIES.md#e207) [E208](DEPENDENCIES.md#e208) [E210](DEPENDENCIES.md#e210) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216) [E217](DEPENDENCIES.md#e217)

<a id="theorem-wire.lower_every_field"></a>

### [`Wire.lower_every_field`](../TensorFrontier/PlaneExistence.lean#L17)

```lean
∀ (F : Type u_1) [inst : Field F] {m : ℕ},
  1 ≤ m → ↑m ^ 2 / √(↑m ^ 2 - 1 / 4) ≤ TensorFrontier.sigma F (2 * m + 1)
```

177 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E099](DEPENDENCIES.md#e099) [E100](DEPENDENCIES.md#e100) [E101](DEPENDENCIES.md#e101) [E102](DEPENDENCIES.md#e102) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E109](DEPENDENCIES.md#e109) [E110](DEPENDENCIES.md#e110) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E132](DEPENDENCIES.md#e132) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E143](DEPENDENCIES.md#e143) [E144](DEPENDENCIES.md#e144) [E145](DEPENDENCIES.md#e145) [E146](DEPENDENCIES.md#e146) [E148](DEPENDENCIES.md#e148) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E153](DEPENDENCIES.md#e153) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E156](DEPENDENCIES.md#e156) [E157](DEPENDENCIES.md#e157) [E158](DEPENDENCIES.md#e158) [E159](DEPENDENCIES.md#e159) [E160](DEPENDENCIES.md#e160) [E161](DEPENDENCIES.md#e161) [E162](DEPENDENCIES.md#e162) [E163](DEPENDENCIES.md#e163) [E164](DEPENDENCIES.md#e164) [E165](DEPENDENCIES.md#e165) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E170](DEPENDENCIES.md#e170) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E178](DEPENDENCIES.md#e178) [E182](DEPENDENCIES.md#e182) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E185](DEPENDENCIES.md#e185) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E188](DEPENDENCIES.md#e188) [E189](DEPENDENCIES.md#e189) [E190](DEPENDENCIES.md#e190) [E191](DEPENDENCIES.md#e191) [E194](DEPENDENCIES.md#e194) [E195](DEPENDENCIES.md#e195) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E204](DEPENDENCIES.md#e204) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E207](DEPENDENCIES.md#e207) [E208](DEPENDENCIES.md#e208) [E210](DEPENDENCIES.md#e210) [E212](DEPENDENCIES.md#e212) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216) [E217](DEPENDENCIES.md#e217)

<a id="theorem-wire.odd_growth"></a>

### [`Wire.odd_growth`](../TensorFrontier/PlaneExistence.lean#L21)

```lean
∀ {ε : ℝ},
  0 < ε →
    ∃ M,
      ∀ (m : ℕ),
        M ≤ m →
          ∀ (F : Type u_1) [inst : Field F],
            1 / 8 ≤ ↑m * (TensorFrontier.sigma F (2 * m + 1) - ↑m) ∧
              ↑m * (TensorFrontier.sigma F (2 * m + 1) - ↑m) ≤ 5 / 16 + ε
```

258 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E099](DEPENDENCIES.md#e099) [E100](DEPENDENCIES.md#e100) [E101](DEPENDENCIES.md#e101) [E102](DEPENDENCIES.md#e102) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E109](DEPENDENCIES.md#e109) [E110](DEPENDENCIES.md#e110) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E132](DEPENDENCIES.md#e132) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E143](DEPENDENCIES.md#e143) [E144](DEPENDENCIES.md#e144) [E145](DEPENDENCIES.md#e145) [E146](DEPENDENCIES.md#e146) [E148](DEPENDENCIES.md#e148) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E153](DEPENDENCIES.md#e153) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E156](DEPENDENCIES.md#e156) [E157](DEPENDENCIES.md#e157) [E158](DEPENDENCIES.md#e158) [E159](DEPENDENCIES.md#e159) [E160](DEPENDENCIES.md#e160) [E161](DEPENDENCIES.md#e161) [E162](DEPENDENCIES.md#e162) [E163](DEPENDENCIES.md#e163) [E164](DEPENDENCIES.md#e164) [E165](DEPENDENCIES.md#e165) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E170](DEPENDENCIES.md#e170) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E178](DEPENDENCIES.md#e178) [E182](DEPENDENCIES.md#e182) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E185](DEPENDENCIES.md#e185) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E188](DEPENDENCIES.md#e188) [E189](DEPENDENCIES.md#e189) [E190](DEPENDENCIES.md#e190) [E191](DEPENDENCIES.md#e191) [E194](DEPENDENCIES.md#e194) [E195](DEPENDENCIES.md#e195) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E204](DEPENDENCIES.md#e204) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E207](DEPENDENCIES.md#e207) [E208](DEPENDENCIES.md#e208) [E210](DEPENDENCIES.md#e210) [E212](DEPENDENCIES.md#e212) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216) [E217](DEPENDENCIES.md#e217)

<a id="theorem-wire.plane"></a>

### [`Wire.plane`](../TensorFrontier/PlaneExistence.lean#L14)

```lean
∀ (F : Type u_1) [inst : Field F], OAI.Hierarchy.HasSpectralFlat F 2
```

1 local declarations including the result. External theorems [E212](DEPENDENCIES.md#e212)

<a id="theorem-wire.problem_8_3"></a>

### [`Wire.problem_8_3`](../TensorFrontier/PlaneExistence.lean#L29)

```lean
∃ M,
  ∀ (m : ℕ),
    M ≤ m →
      ∀ (F : Type u_1) [inst : Field F],
        1 / (8 * ↑m) ≤ TensorFrontier.sigma F (2 * m + 1) - ↑m ∧
          TensorFrontier.sigma F (2 * m + 1) - ↑m ≤ 1 / (2 * ↑m)
```

261 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E099](DEPENDENCIES.md#e099) [E100](DEPENDENCIES.md#e100) [E101](DEPENDENCIES.md#e101) [E102](DEPENDENCIES.md#e102) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E109](DEPENDENCIES.md#e109) [E110](DEPENDENCIES.md#e110) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E132](DEPENDENCIES.md#e132) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E143](DEPENDENCIES.md#e143) [E144](DEPENDENCIES.md#e144) [E145](DEPENDENCIES.md#e145) [E146](DEPENDENCIES.md#e146) [E148](DEPENDENCIES.md#e148) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E153](DEPENDENCIES.md#e153) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E156](DEPENDENCIES.md#e156) [E157](DEPENDENCIES.md#e157) [E158](DEPENDENCIES.md#e158) [E159](DEPENDENCIES.md#e159) [E160](DEPENDENCIES.md#e160) [E161](DEPENDENCIES.md#e161) [E162](DEPENDENCIES.md#e162) [E163](DEPENDENCIES.md#e163) [E164](DEPENDENCIES.md#e164) [E165](DEPENDENCIES.md#e165) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E170](DEPENDENCIES.md#e170) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E178](DEPENDENCIES.md#e178) [E182](DEPENDENCIES.md#e182) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E185](DEPENDENCIES.md#e185) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E188](DEPENDENCIES.md#e188) [E189](DEPENDENCIES.md#e189) [E190](DEPENDENCIES.md#e190) [E191](DEPENDENCIES.md#e191) [E194](DEPENDENCIES.md#e194) [E195](DEPENDENCIES.md#e195) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E204](DEPENDENCIES.md#e204) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E207](DEPENDENCIES.md#e207) [E208](DEPENDENCIES.md#e208) [E210](DEPENDENCIES.md#e210) [E212](DEPENDENCIES.md#e212) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216) [E217](DEPENDENCIES.md#e217)

<a id="theorem-wire.theta"></a>

### [`Wire.theta`](../TensorFrontier/PlaneExistence.lean#L43)

```lean
∀ (F : Type u_1) [inst : Field F],
  (fun m => TensorFrontier.sigma F (2 * m + 1) - ↑m) =Θ[Filter.atTop] fun m => 1 / ↑m
```

264 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E099](DEPENDENCIES.md#e099) [E100](DEPENDENCIES.md#e100) [E101](DEPENDENCIES.md#e101) [E102](DEPENDENCIES.md#e102) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E109](DEPENDENCIES.md#e109) [E110](DEPENDENCIES.md#e110) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E132](DEPENDENCIES.md#e132) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E143](DEPENDENCIES.md#e143) [E144](DEPENDENCIES.md#e144) [E145](DEPENDENCIES.md#e145) [E146](DEPENDENCIES.md#e146) [E148](DEPENDENCIES.md#e148) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E153](DEPENDENCIES.md#e153) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E156](DEPENDENCIES.md#e156) [E157](DEPENDENCIES.md#e157) [E158](DEPENDENCIES.md#e158) [E159](DEPENDENCIES.md#e159) [E160](DEPENDENCIES.md#e160) [E161](DEPENDENCIES.md#e161) [E162](DEPENDENCIES.md#e162) [E163](DEPENDENCIES.md#e163) [E164](DEPENDENCIES.md#e164) [E165](DEPENDENCIES.md#e165) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E170](DEPENDENCIES.md#e170) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E178](DEPENDENCIES.md#e178) [E182](DEPENDENCIES.md#e182) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E185](DEPENDENCIES.md#e185) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E188](DEPENDENCIES.md#e188) [E189](DEPENDENCIES.md#e189) [E190](DEPENDENCIES.md#e190) [E191](DEPENDENCIES.md#e191) [E194](DEPENDENCIES.md#e194) [E195](DEPENDENCIES.md#e195) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E204](DEPENDENCIES.md#e204) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E207](DEPENDENCIES.md#e207) [E208](DEPENDENCIES.md#e208) [E210](DEPENDENCIES.md#e210) [E212](DEPENDENCIES.md#e212) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216) [E217](DEPENDENCIES.md#e217)

<a id="theorem-wire.uniform_upper"></a>

### [`Wire.uniform_upper`](../TensorFrontier/OddUpper.lean#L77)

```lean
∀ {ε : ℝ},
  0 < ε →
    ∃ M,
      ∀ (m : ℕ),
        M ≤ m →
          ∀ (F : Type u_2) [inst : Field F],
            ↑m * (TensorFrontier.sigma F (2 * m + 1) - ↑m) ≤ 5 / 16 + ε
```

207 local declarations including the result. External theorems [E001](DEPENDENCIES.md#e001) [E002](DEPENDENCIES.md#e002) [E003](DEPENDENCIES.md#e003) [E004](DEPENDENCIES.md#e004) [E005](DEPENDENCIES.md#e005) [E006](DEPENDENCIES.md#e006) [E098](DEPENDENCIES.md#e098) [E101](DEPENDENCIES.md#e101) [E103](DEPENDENCIES.md#e103) [E104](DEPENDENCIES.md#e104) [E105](DEPENDENCIES.md#e105) [E106](DEPENDENCIES.md#e106) [E107](DEPENDENCIES.md#e107) [E108](DEPENDENCIES.md#e108) [E114](DEPENDENCIES.md#e114) [E115](DEPENDENCIES.md#e115) [E116](DEPENDENCIES.md#e116) [E117](DEPENDENCIES.md#e117) [E118](DEPENDENCIES.md#e118) [E119](DEPENDENCIES.md#e119) [E120](DEPENDENCIES.md#e120) [E121](DEPENDENCIES.md#e121) [E122](DEPENDENCIES.md#e122) [E123](DEPENDENCIES.md#e123) [E124](DEPENDENCIES.md#e124) [E125](DEPENDENCIES.md#e125) [E126](DEPENDENCIES.md#e126) [E127](DEPENDENCIES.md#e127) [E128](DEPENDENCIES.md#e128) [E131](DEPENDENCIES.md#e131) [E133](DEPENDENCIES.md#e133) [E134](DEPENDENCIES.md#e134) [E135](DEPENDENCIES.md#e135) [E136](DEPENDENCIES.md#e136) [E138](DEPENDENCIES.md#e138) [E141](DEPENDENCIES.md#e141) [E150](DEPENDENCIES.md#e150) [E151](DEPENDENCIES.md#e151) [E152](DEPENDENCIES.md#e152) [E154](DEPENDENCIES.md#e154) [E155](DEPENDENCIES.md#e155) [E162](DEPENDENCIES.md#e162) [E164](DEPENDENCIES.md#e164) [E166](DEPENDENCIES.md#e166) [E167](DEPENDENCIES.md#e167) [E168](DEPENDENCIES.md#e168) [E169](DEPENDENCIES.md#e169) [E174](DEPENDENCIES.md#e174) [E175](DEPENDENCIES.md#e175) [E176](DEPENDENCIES.md#e176) [E177](DEPENDENCIES.md#e177) [E183](DEPENDENCIES.md#e183) [E184](DEPENDENCIES.md#e184) [E186](DEPENDENCIES.md#e186) [E187](DEPENDENCIES.md#e187) [E190](DEPENDENCIES.md#e190) [E196](DEPENDENCIES.md#e196) [E197](DEPENDENCIES.md#e197) [E199](DEPENDENCIES.md#e199) [E201](DEPENDENCIES.md#e201) [E203](DEPENDENCIES.md#e203) [E205](DEPENDENCIES.md#e205) [E206](DEPENDENCIES.md#e206) [E210](DEPENDENCIES.md#e210) [E213](DEPENDENCIES.md#e213) [E214](DEPENDENCIES.md#e214) [E215](DEPENDENCIES.md#e215) [E216](DEPENDENCIES.md#e216)

<a id="section-inner_cat_zero"></a>

## inner_cat_zero

| Declaration | Kind | Build | Source |
| --- | --- | --- |
| [`inner_cat_zero`](#theorem-inner_cat_zero) | theorem | Mathlib only | [InnerMetric.lean#L24](../TensorFrontier/InnerMetric.lean#L24) |

<a id="theorem-inner_cat_zero"></a>

### [`inner_cat_zero`](../TensorFrontier/InnerMetric.lean#L24)

```lean
∀ (E : Type u_2) [inst : NormedAddCommGroup E] [InnerProductSpace ℝ E], TensorFrontier.CAT0 E
```

5 local declarations including the result. No tracked external theorem.
