# 草稿与 Lean 证明的对应表

本表对应项目中的 `paper/main.tex`，覆盖其中全部 **22 个带标签的 theorem、lemma、proposition、corollary**。标签是定位依据；章节内的自动编号可能随稿件编辑变化。

下表列出实际已检查的声明及其所在模块。一个纸面结论可能拆成构造、数值估计、极限和闭包四类声明。“接口”表示该声明显式接收前面的数学结论；这些输入在最终主定理中均由已证明的定理提供。`Main.lean` 的主定理没有未证明的数学输入。

需要特别区分：`lem:taulimit` 中完整的收敛等式 `τ_r → τ_*` 没有单独形式化。主证明采用已检查的有限二项式估计，直接得到充分大的 `r` 上统一严格小于 `1/3` 的阈值。该替代及其准确范围在下表和文末说明；本表不把它称为原引理全文的逐字形式化。

除特别注明外，声明的命名空间为 `SingleTuran`，模块均位于 `SingleTuran/` 目录。例如 `Endpoint.endpoint_seed` 的完整名称是 `SingleTuran.Endpoint.endpoint_seed`。

## 1. 主定理与推论

| 稿件标签 | 已检查的声明与模块 | 对应范围 |
| --- | --- | --- |
| `thm:main` | `closure_single_eq_family`；`main_theorem` — `Main.lean` | 前者直接给出存在统一阈值 `R` 后的 `closedSingleTuranSpectrum r = familyTuranSpectrum r`。后者同时给出完整区间描述。 |
| `cor:interval` | `full_interval_corollary` — `Main.lean` | 同一 `R` 后，单禁图谱闭包等于任意禁图族谱，且等于 `{0} ∪ Icc (alpha r) 1`。 |
| `cor:approximation` | `approximation_corollary` — `Main.lean`；`approximation_of_main` — `FinalTransfer.lean` | 量词顺序为先选 `R`，再任取 `r≥R`、禁图族和正误差，最后得到有边的有限禁图。允许无限族和空族。 |

## 2. Lagrangian、乘积与分离

| 稿件标签 | 已检查的声明与模块 | 对应范围 |
| --- | --- | --- |
| `lem:separation` | `separation_bounds`、`separation_density_tendsto`、`separation_mem_closedSpectrum` — `Separation.lean` | 使用实际有限图 `SingleSpectrum.RGraph.denseProduct`，证明有边、`z≤π≤z/samplingFactor r N`、密度收敛及闭包成员关系。`TemplateProductExclusion` 是引理的实际乘积无同态假设。 |
| `lem:rectangles` | `separated_edge_sums_coordinate`、`even_edge_sums_xor` — `BinaryLabels.lean`；支撑模块 `CoordinateSwitch.lean`、`CoordinateRectangles.lean` | 分别对应 (i) 常值或单坐标依赖，以及 (ii) XOR 分解。从实际乘积边的交换出发证明矩形恒等式；`r≥3`、各因子 pair-covered 且有边等本小节的共同假设在 Lean 中显式列出。XOR 用 `ZMod 2` 的和表示。 |

## 3. 有界碰撞数据与端点种子

| 稿件标签 | 已检查的声明与模块 | 对应范围 |
| --- | --- | --- |
| `lem:cancellation` | `boundedCollision_cancellation` — `Collision.lean` | 实际 `K_n × X → T` 同态给出 `X → T`。`collisionBound` 与稿件显示的 `K(d,L,D)` 相同，且不依赖目标顶点数。有限选列、选行步骤在 `CollisionSelection.lean`。 |
| `lem:seedinput` | `Endpoint.endpoint_seed` — `EndpointSeed.lean` | 无条件证明 `∃η>0, Icc (alpha 10) ((1+η)*alpha 10) ⊆ bcClosure 10 15 3`。实际有限端点模板的碰撞界见 `Endpoint.seedTenGraph_hasBoundedCollision` — `EndpointTenTemplates.lean`；完整端点分析及图最大值识别已经接入，不以种子命题为公理。 |
| `lem:wideseed` | `wide_seed_of_endpoint_seed`、`iterated_seed_join_interval` — `SeedWidening.lean` | 接收端点种子的通用接口，应用于 `Endpoint.endpoint_seed` 即得稿件结论。实际 join、anchors 的 Lagrangian 和碰撞界在 `JoinLagrangian.lean`、`AnchorLagrangian.lean`、`CollisionJoins.lean`、`JoinClosures.lean`；`L,D` 在逼近精度之前固定。 |

## 4. 有界碰撞类的有限传播

| 稿件标签 | 已检查的声明与模块 | 对应范围 |
| --- | --- | --- |
| `lem:thetabc` | `thetaGraph_spec` — `ThetaCollision.lean`；`lagrangian_thetaGraph` — `ThetaConstruction.lean` | 给出实际 `thetaGraph G F`，同时证明精确 Lagrangian 恒等式和 `BC(d,L*n+1,n*D)`。代码以 `d=s+1` 索引，使用非空有限顶点类型以取到最优权重；闭包中的模板统一用 `Fin (n+1)`，允许空边集。 |
| `lem:mesh` | `exists_lagrangian_closure_mesh` — `LagrangianMesh.lean`；`standardMesh_isMultiplicativeMesh` — `MultiplicativeMesh.lean` | 有限递增族的首项为 `alpha s`、末项为 `1`，相邻项满足乘法形式 `c_(i+1)≤(3/2)c_i`，并属于实际有限 Lagrangian 的闭包。`exists_coefficient_graph_mesh` 另外选择后续传播所用的实际有限系数图，保留 `31/20` 的余量。 |
| `prop:propagation` | `wide_bc_interval_propagates` — `BCPropagation.lean`；`bcInterval_propagate_finite_mesh` — `FinitePropagation.lean` | 从三倍初始区间推出每个固定 `β<1` 的 `HasBCInterval d (alpha d) β`。该定义是存在有限 `L,D` 的真实闭包区间。`propagation_and_initial_interval_of_endpoint_seed` — `InternalProof.lean` 将其与已证明的种子连接。 |

## 5. 分离计数、初始区间与三分之一以内

| 稿件标签 | 已检查的声明与模块 | 对应范围 |
| --- | --- | --- |
| `lem:targetsup` | `twoPartTarget_lagrangian_le_profile` — `TwoPartTargets.lean`；`twoPartTarget_lagrangian_tendsto_profile` — `TargetSupremum.lean`；`twoPartHomClass_sup_eq_of_tendsto` — `DominantTargetClass.lean` | 分拆为每个实际目标的上界，以及第二部分大小趋于无穷时的实际目标 Lagrangian 极限。用于分离时采用目标类的逆同态闭包 `twoPartHomClass`；同态单调性与实际目标极限证明其上确界仍是同一个 `profileMaximum`。 |
| `lem:trace` | `target_trace_bound`、`factor_trace_lagrangian_le_template` — `TargetTrace.lean`；`diagonalTraceHomOfEnumerations`、`lagrangian_le_of_complete_prod_hom` — `TraceTransport.lean` | 从实际目标同态和单坐标部指示函数推出所选因子的 Lagrangian 上界。代码直接构造对角 trace 同态，避免把稿件中的整个 shadow 乘积另作一个主要对象；最小最优支撑和消去引理均已接入。 |
| `prop:separated` | `separated_profile_mem_closedSpectrum` — `DominantClosure.lean`；`separated_profile_mem_of_bcClosure`、`separated_interval_of_bcClosure` — `DominantBCProfile.lean` | 前者对实际固定模板证明谱闭包成员关系，后两者用于闭包系数及整段区间。实际无同态、目标极限和分离条件已经由前面的声明证明。`J` 非空、内部计数和模板有边等上下文条件在签名中显式列出。 |
| `lem:smallinterval` | `exists_initial_interval_of_fixed_bc_interval`、`initial_interval_at_uniformity_of_fixed_bc_interval` — `InitialInterval.lean`；`initial_interval_of_anchor_intervals` — `AnchorIntervalAnalysis.lean` | 由一个固定维数上的三倍 BC 区间得到充分大 `r` 上的固定正区间。形式化选择 `δ=3*(1/3)^d`；这是满足原存在性结论的较小固定端点。实际 anchored targets、排除和闭包论证在 `InitialAnchorTarget.lean`、`InitialAnchorExclusion.lean`、`InitialAnchorClosure.lean`。 |
| `prop:third` | `eventually_interval_below_third_of_propagation` — `ProfileIntervals.lean`；`exists_separated_third_profile` — `PoissonProfileChoice.lean` | 对每个固定 `0<ρ<1/3` 得到最终的 `[alpha r,ρ]`。接口中的传播与初始区间输入由 `propagation_and_initial_interval_of_endpoint_seed Endpoint.endpoint_seed` 提供。有限 `J`、系数类及碰撞界先于充分大的 `r` 选择。 |

## 6. 短偶数串与主坐标

| 稿件标签 | 已检查的声明与模块 | 对应范围 |
| --- | --- | --- |
| `lem:taulimit` | **替代其在主证明中的用途**：`eventually_zeroTwoThreshold`、`exists_uniform_zeroTwoThreshold_below_third` — `FiniteThreshold.lean`；`limitingThreshold_between`、`limitingThreshold_le` — `PoissonThreshold.lean` | 完整等式 `τ_r→τ_*` 未单独形式化。已证明极限表达式的上确界位于 `(1/4,1/3)`，并有更强上界 `50/151`；主证明直接使用最终有效的有限阈值 `50000/150849<1/3`。不宣称另行证明了稿件的最大值达到性或最大值收敛。 |
| `lem:zerotwo` | `zeroTwo_label_deletion`、`zeroTwo_deletion`、`lagrangian_le_max_induce_of_zeroTwo` — `ZeroTwo.lean` | 用逐点阈值条件 `IsZeroTwoThreshold r z` 表达稿件中 `z≥τ_r` 所提供的不等式，再证明实际零标号诱导子图保留严格 Lagrangian 下界。主证明的阈值输入由 `FiniteThreshold.lean` 直接提供。 |
| `lem:dominant` | `dominant_coordinate_of_short_even_profiles` — `Dominant.lean`；支撑模块 `DominantNormalization.lean`、`DominantTokens.lean`、`DominantCounts.lean`、`DominantRoots.lean` | 同时给出 XOR、主坐标区间、次要坐标最大计数之和不超过二，以及次要因子的分类。`lower,M` 是显式上下界，取 `min J,max J` 即为稿件形式。恒零情形包含在 `{0,2}` 分支；恰好一个的分支给出每条边共有的唯一标号一顶点。 |
| `prop:even` | `short_even_profile_mem_closedSpectrum` — `DominantClosure.lean`；`twoPartTarget_short_even_excludes_hom` — `DominantEvenProfile.lean`；`short_even_profile_mem_of_bcClosure`、`even_profile_value_of_bcClosure_interval` — `DominantBCProfile.lean` | 前者是实际模板版本的谱闭包结论，实际无同态论证已证明；后两者将严格余量传入闭包系数及区间。阈值使用 `IsZeroTwoThreshold`，两种 erosion 使用 `erosionOne`、`erosionTwo`。 |

## 7. Binomial–Poisson 极限与跨越屏障

| 稿件标签 | 已检查的声明与模块 | 对应范围 |
| --- | --- | --- |
| `lem:binpoisson` | `tendsto_kappa_poissonMaximum` — `BinomialPoisson.lean`；定义在 `PoissonProfile.lean` | 对每个固定有限 `E`，实际二项式轮廓最大值收敛到实际 Poisson 有限和在非负参数上的上确界，包含空 `E`。证明把最大值的均值限制在固定紧区间，再取子列；没有把点态收敛直接当成最大值收敛。 |
| `prop:pastbarrier` | `eventually_interval_past_barrier` — `EndpointConsequences.lean`；`eventually_interval_past_barrier_of_third`、`eventually_interval_past_barrier_of_propagation` — `ProfileIntervals.lean` | 第一项是已消去种子输入的无条件结论 `[alpha r,37/100]⊆closedSingleTuranSpectrum r`。固定模八集合由 `exists_fixed_residueProfile_binomial` — `PoissonProfileChoice.lean` 提供；其两个 erosion 和 `0.99*kappa>0.37` 的严格余量均在同一个最终范围内成立。 |

## 8. 复核时需要对齐的定义

| 稿件对象 | Lean 对象与约定 |
| --- | --- |
| 普通单禁图密度 `π_r(F)` | `SingleSpectrum.RGraph.turanDensity`，由禁止单射副本的实际有限极值数定义；同态上确界是后续证明的恒等式。 |
| `Π_r^(1)`、`C_r` | `SingleSpectrum.singleTuranSpectrum`、`SingleSpectrum.closedSingleTuranSpectrum`；后者是真实拓扑闭包。 |
| `Π_r^(∞)` | `familyTuranSpectrum`。`Family r` 是具有至少一条边的有限禁图的任意集合，包含空集合。 |
| `α_r`、`L_r` | `alpha r`、`lagrangianClosure r`。后者是实际有限图 Lagrangian 值的闭包；零值由非空顶点集上的空边集实现。 |
| `BC(d,L,D)`、对应值的闭包 | `HasBoundedCollision`、`CollisionData`、`bcClosure d L D`。辅助图及其度界是实际数据。 |
| `Z_r(J,(b_d))` | `profileMaximum r J b`。代码的参数 `p` 是第一部分 `A` 的质量，即稿件此处的 `1-x`；最大值相同。 |
| `κ_r(E)`、Poisson 右端 | `kappa r E`、`poissonMaximum E`；`poissonWeight j t = exp(-t)*t^j/j!`，采用实数有限和。 |
| `E_1(J)`、`E_2(J)` | `erosionOne J`、`erosionTwo J` — `CountSets.lean`。以最小必需成员向上加一或加二构造有限集，避免自然数减法在零处截断；在稿件的 `min J≥8` 范围内与整数定义一致。 |
| `Θ_d`、`Υ_r` | `theta d b c`、`upsilon r b`。`theta` 从实际多项式在 `[0,1]` 上的上确界定义，再证明达到性与公式。 |

## 9. 主证明中未单列带标签定理的连接

| 稿件位置／用途 | 实际声明与模块 |
| --- | --- |
| `eq:homformula`：普通密度的同态避免 Lagrangian 公式 | `SingleSpectrum.RGraph.turanDensity_eq_homAvoidingLagrangianSup` — `SingleSpectrum/Turan/DensityBridge.lean`。这是已证明结论；`DensityLagrangianBridge` 只是此前组织依赖的命题接口。 |
| `eq:join`、anchors 与碰撞界 | `lagrangian_sumJoin` — `JoinLagrangian.lean`；`lagrangian_addAnchors` — `AnchorLagrangian.lean`；`CollisionData.sumJoin`、`HasBoundedCollision.addAnchors` — `CollisionJoins.lean`。 |
| `eq:thetaformula` 及反复传播 | `theta_formula`、`theta_eq_mul_upsilon`、`tendsto_theta_iterates` — `ThetaAnalysis.lean`；`theta_overlap_bound` — `ThetaBounds.lean`。 |
| `eq:poissonresidues` | `poissonResidue_eq_fourier_re`、`tendsto_poissonResidue`、`tendsto_sum_poissonResidue` — `PoissonResidues.lean`。后续使用精确 Fourier 恒等式及其极限，不需要稿件中具体的指数误差常数。 |
| `eq:upsilon`：单禁图谱保持性 | `ordinaryTree_turanDensity_eq_upsilon`、`ordinary_transfer` — `OrdinaryTransfer.lean`。实际有限树、上下界均独立证明；不以未取得的外部论文原文作为假设。详见 `external-inputs.md`。 |
| §8：从 `37/100` 填充到 `1` | `eventually_upsilon_alpha_lt_thirty_seven_hundredths` — `TransferAsymptotics.lean`；`interval_extension_in_closure` — `TransferAnalysis.lean`；`eventual_full_interval_of_pastbarrier_and_transfer` — `FinalTransfer.lean`。最终传入已证明的 `ordinary_transfer`。 |
| 起始空隙与最后的任意族谱等式 | `single_density_gap`、`closedSingleTuranSpectrum_subset_gap` — `InitialGap.lean`；`Family.density_gap` — `FamilyDensity.lean`；`thresholdFamily_density_eq`、`familyTuranSpectrum_eq_gap_of_interval` — `FamilyDensityRealization.lean`。通过实际阈值禁图族实现目标密度，未调用一般的任意族谱闭性定理。 |
| 附录 `app:seed` | `Endpoint.seedTenGraph_hasBoundedCollision` — `EndpointTenTemplates.lean`；实际三元、四元及十元图标签与辅助图在 `EndpointThreeCollision.lean`、`EndpointGraphsCollision.lean`、`EndpointTenCollision.lean`。 |

## 10. 证明重组与替代的准确范围

1. **有限零或二阈值。** 主证明使用的接口是 `IsZeroTwoThreshold r z`，即对所有 `x∈[0,1]` 都有二次二项式项不超过 `z*(1-x^r)`。`FiniteThreshold.lean` 用五阶截断及有理系数估计直接证明充分大 `r` 时 `z=50000/150849` 可用。因此 `lem:taulimit` 的完整收敛及最大值达到性不属于已导出的原样结论；所有后续使用均由已证明的有限阈值替代。
2. **主坐标的总计数估计。** `ProductBounds.lean` 的 `sum_le_of_prod_one_sub_lower_bound` 用有限乘积不等式替代对数估计，保留稿件的原阈值 `r>2M²+2M` 与结论 `Σa_i≤M`。后续实际 XOR、边计数和主坐标结论均已连接。
3. **初始区间。** `δ=3*(1/3)^d` 足以证明 `lem:smallinterval`。代码证明相邻 anchor 区间的有限拼接，不需要稿件中用于选择另一个固定正端点的指数渐近式。
4. **概率语言。** 二项式、Poisson 质量、有限期望及矩估计使用真实有限和或已证明收敛的级数。`lem:binpoisson` 的最大值收敛仍完整证明；其紧性来自最大化均值的界，而不是略去尾部控制。
5. **外部结果及最终闭包。** 端点种子与普通迁移均已在项目内证明。最后的任意族密度实现采用实际阈值禁图族，取代一般闭性引用。详细来源与这些证明选择见 `external-inputs.md`。

作者复核主结论时可先打开 `Main.lean`，沿 `EndpointConsequences.lean`、`InternalProof.lean` 和 `FinalTransfer.lean` 查看组合；需要检查某个纸面步骤时，再使用上表标签定位具体构造或估计。
