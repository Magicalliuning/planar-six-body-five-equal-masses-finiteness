# 复算说明

本包供指定的 Laptop WSL2 Ubuntu-26.04 使用。只在本槽下新建独立子目录。无需访问旧参考目录、网络或系统包管理器，也不修改系统 Python。Mac 只负责编辑和文件传输。

## 入口

将包含 SHA256SUMS、证书目录 cert、脚本、pkgs、flint-wheel.whl 的完整交付目录放在以下路径内。此次归档的远端副本位于该路径的 release 子目录。

```text
./
```

在已有执行许可的计算时段内，通过指定 SSH 入口运行。例子只做离线构建及小例自测。

```sh
bash <<'WSL'
set -e
cd ./release
bash replay.sh smoke
WSL
```

每次执行均新建 replay.XXXXXXXX 子目录并输出路径。脚本将工作进程及子进程限制在逻辑 CPU 24–27，nice 值为 19，四个线程变量均为 1。每次启动计算前检查可用内存至少 12 GiB。脚本拒绝在本次冲刺日 07:30 或之后新开计算，主 CRT 每个素数也有同一检查。时间以 Asia/Shanghai 为准。长重放需要充足的单独计算窗口。

| 命令 | 复算范围 |
|---|---|
| `bash replay.sh smoke` | 解包本槽依赖、编译五个共享库，做整数打包除法、显式小行列式、掉次和插值回归，核对 No. 94 两阶力矩的代数恒等式。 |
| `bash replay.sh product-smoke` | 独立编译 61 位素数上的乘积核验程序，测试带符号大整数读入、全部节点的次序以及逐列篡改。 |
| `bash replay.sh product C2`、`product C4a`、`product C4b` 或 `product all` | 不做大整数除法，直接验证原三分量范数和完整因子乘积的整数恒等式。每图输出的素数、节点、界和检测计数必须与归档的 product_*.json 相同。 |
| `bash replay.sh fibres C2`、`fibres C4a` 或 `fibres C4b` | 单独复核一张 C 图的输入守卫、二元范数和小因子，从归档整数式算到三处有限代数的全部根。重算两处 G3 留出和三处 G2。复用整数主投影和整数商，不重做整数 CRT、范数大整数除法或 B4。 |
| `bash replay.sh audit B4` | 核验交付清单，重建 B4 输入、三条整数投影、公因子和所有特殊纤维，核验二阶相容性。 |
| `bash replay.sh audit 7` | 重新计算三条关于 h 的整数结式，重建主投影、精确除法、辅助互素性及全部例外。 |
| `bash replay.sh audit C2` | 包含 B4，这是 C2 在一个等质量特例上的依赖。 |
| `bash replay.sh audit C4a` 或 `bash replay.sh audit C4b` | 仅核验相应的 C 图。 |
| `bash replay.sh audit all` | 以上各步与小素数回归。复用原始 CRT 余数及 C 的直接整数点值。重算三个 C 图的两组留出结式、主素数的辅助结式及所有根上的排除。 |
| `bash replay.sh regenerate all` | 在 audit 的基础上重新生成原始 C 方程、所有构造素数的余数和 C 的整数点值。也可将 all 换为某一图。 |

product、fibres、audit 和 regenerate 都会核对 SHA256SUMS。product 是额外的独立入口，不随 audit 或 regenerate 重做。重算所得整数多项式、原始余数逐项摘要表和整数点值须与归档逐字节相同。随机性不参与证明。脚本用 Python 的 assert 检查等式、单位和次数，必须禁用优化模式，入口已清除 PYTHONOPTIMIZE。任意异常或检验失败均使重放以非零状态退出。仅当看见相应的成功结尾时才可把该次重放记为通过。

## 依赖和信任范围

- 指定 Python 为 `python3`，优先使用 `${PYDEPS:-.}`。需要它已有的 NumPy、SciPy。Python-FLINT 0.9.0 从本槽的原始轮包解压。Python 版本及包路径见 cert/smoke.log。
- 从本槽五个 Debian 包解出 GCC 15 的 cc1、ISL、MPC 和 FLINT 3.4 运行库与开发文件。用系统自带 as 和 ld 生成用户空间共享库。需要系统 GMP、MPFR、glibc 及本机支持的 znver4 指令集。C 和 ctypes 声明使用此环境的小端 64 位 ABI。编译产物摘要见 cert/build_match.log。交付源码在独立目录重建后，五个常规库和单独的乘积核验库已再次与使用的二进制文件逐字节比较，见 [构建核对](cert/release_builds.log)。
- product_check.c 单独编译为第六个共享库，使用系统已有的 libgcc_s.so.1。product_check.py 只读归档整数系数，不加载原计算脚本。product_smoke.py 在 27 个小例上用逐点代入检验变换次序，在每个输入列单独加一，共 189 个负例。
- algebra94.py 在整数整式环内核回共享点平移、带符号系带微分、第一力矩的三种参数分解与上翼相位消元。
- 输入转换使用 n7sym.py、probe_b.py、b_sym.py、c_system.py、c_remove.py。独立的 source_guard.py 反向验证 No. 7 的 E、F 与 B4 对称代换，按原始加权和重新构造 C 的 D、N、L 及距离比，检查每次清理掉的因子。norm_guard.py 交换 Kronecker 代换次序，重算六个二元范数并检查参数内容。
- crt_job.py、ccrt.py 与 c_tail.py 负责构造余数。快速求值程序用 fastres.c、cgrid.c 和 cinterp.inc。普通整数点上的独立检查使用 fastres.c 中的 bivar 或 cref.c。c_evalexact.py 给出 C 的独立整数点。crt_audit.py、c_audit.py、ks.py、c_project.py 负责精确重构、限界和除法。poly_checks.py 从交付的二进制整数重新取模，比对全部原始余数，含支撑内的尾部零。
- auxiliary.py 用 Frobenius 幂与 gcd 复核 B4 的不可约性，并分别验证 C 的 34 个质量立方结式所用平方自由部分和重因子。
- 特殊纤维的核验在 n7_verify.py、witness7.py、n7_offline.py、b_fiber.py、b_extra.py、c_exception.py 中。所有 C 根的核验在 c_ring.py、c_shape.py、all_roots.py 与 torque.py 中。all_roots.py 在主素数另从未展开的系带导数建立矩阵，逐行验证返回解，再用关于 R 的多项式除法复核两种上翼相位条件。核验时再次检查候选坐标加一会被拒绝。
- coefficient_links.py 从 cgen 按二项式定理核对三张图参数变换前后的结式输入，再从质量筛选表还原每张图的 V 和剩余因子。交付目录中也可单独用 `python coefficient_links.py cert` 复核。该脚本和下列 bridge_check.py 的独立运行都需要先在同一 WSL 槽内设置前述资源限制和 Python 路径，使用已解压的 Python-FLINT。
- bridge_check.py 不导入其他项目脚本，直接从序列化整数系数出发，在主素数和两个留出上用 3×3 乘法矩阵重算两个范数、核对商、导数、参数单位和存档 H 的全系数。它也可用 `python bridge_check.py cert` 在本槽归档目录直接检查。
- 猜测数据可作为证明见证重用。No. 7 的因子和坐标来自 n7_guess.py、n7_coordinates.py。C 的低次因子和重数存在 cert/cdiag/*_exact.json、*_valuation.json 与 c_catalogue.py 中。c_sub.py 与 csub.c 仅用于发现 x(t)。这些候选的唯一性与完整性由另外的整除、互素、保持次数和单根检查保证。regenerate 也可重用这些见证，无需重现实验搜索顺序。
- exploratory 只保留早期探测及依赖获取材料。复算无需运行其中的脚本。生成过程的时间、进程编号和耗时不需要逐字节相同。没有联网、投稿、推送或 Lean 验收步骤。

## 证书定位

| 目录或文件 | 作用 |
|---|---|
| cert/crt7、cert/crtB1 至 crtB3、cert/crtC2、cert/crtC4a、cert/crtC4b | params.json、原始余数 raw、逐项摘要 hashes.txt、整数系数 bounded*.bin 和 audit.json。 |
| cert/crt7/quotient.bin | 主结式去掉已证例外因子后的整数商。 |
| cert/b_part*.bin | B4 公因子的五个平方自由层。 |
| cert/crtC*/extra | G3 的两个独立留出与 G2 的主素数及两个留出。 |
| cert/crtC*/value_*.json | 三个直接整数点处的三分量十六进制值，仍包含被平移掉的 t 幂。 |
| cert/crtC*/common.bin、remaining.bin、quotient.bin、norm.json | C 的 V、剩余因子、最终商、证明界和 SHA-256。 |
| cert/cgen、cert/cnorm、cert/cdiag | C 的中间方程、去内容的二元范数和有限域根表示。npy 系数由常数项起升序存放。 |
| cert/limits.json、cert/ARTIFACTS.tsv | 全部 11 个主辅结式的支撑证据，所有归档整数多项式的次数、高度及 SHA-256。 |
| cert/product_review、cert/product_smoke.log | 三个大整数范数的额外直接乘积证书、日志和独立内核自测。 |
| cert/release_smoke.log、cert/release_builds.log、cert/bundle_negative.log | 交付版离线构建检查、六个二进制摘要、文件篡改及丢失和重复测试。 |
| cert/resource_snapshot.log | WSL 入口在 03:20:49 至 07:00:28 记录的可用内存、进程亲和性和线程限制抽样。 |
| cert/replay_deltas | 四份重放输入清单与相对交付版有差别的旧脚本，专用于核实历史记录。 |
| cert/reference.sha256 | WSL 内只读参考副本的摘要，路径以原 J9 参考目录为基准，复算无需读取原目录。 |
| AUDIT.md、PROOF7.md、PROOF94.md | 数学推导、整数高度、可提升性及消元完整性。 |
| RESULT.md、PROGRESS.md、SHA256SUMS | 结论、执行记录、文件完整性。 |

清单不含其自身及会被客户端继续写入的会话文件，核验以清单中列出的相对路径为准。

## 本次实际重放的版本

以下四份输入清单的 SHA-256 已由 WSL 核对。每份清单所列的证书文件均与交付版本一致。此前快照的 replay.sh 只包含当时已有的入口。前三份中另有九个 Python 文件的旧版本，交付时增加了对断言被关闭以及部分 JSON 输入含重复键、布尔值、浮点数或特殊常数的拒绝。计算公式没有变化。主证书使用的 C 源码相同。附加复核程序单独运行，日志与原重放分列。

| 输入快照 | 重放方式 | 清单文件数 | 清单 SHA-256 |
|---|---|---:|---|
| reviewB | audit B4 | 390 | `5672462a4637d6bdf82fe5953721197cb7112efd209f1b43a146f6a0e5633a68` |
| review7 | audit 7 | 1800 | `cee48c849c55c7a61afa63e77311158a0fb95d345d9fbd9fa0389ea7d4de633f` |
| reviewC4b | audit C4b | 666 | `c3e18e6fdad221a1ecfe834a04243ca7e78d84c3bec6b16ad30088cc08650b6b` |
| reviewAC | fibres C2、fibres C4a，各用独立的临时输出目录 | 1447 | `cbd8b74c25d07325642900008f2ed4822f63790441bf15e1c3d8192b91a797cd` |

[快照核对记录](cert/replay_deltas/check.log) 列出所有差异。按原始清单复查时，依次读取 cert/replay_deltas/快照名/SHA256SUMS 中的相对路径。若同一快照的 overrides 子目录下有该项，就采用该文件，否则采用本交付包根目录下的同名相对路径。复原应使用本槽新目录，保留本次归档原样。release 根目录的 SHA256SUMS 是完整交付清单，包含这些历史清单。

本次没有执行单次 `audit all` 或 `regenerate all`。原始余数由主计算生成，已从整数文件逐系数反向核对。audit 使用原始余数再次做整数重构。fibres 读取已经完成的整数三分量和商，只重放输入、二元范数、小因子以及三个素数上各自的完整根检验。额外的 product 检查直接读取同一批归档系数。
