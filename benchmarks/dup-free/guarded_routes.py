"""Routed point queries with identical projected graphs and different guard cuts."""
from collections import defaultdict

from run import ZERO, atom, seq, union
from published import writepair


def reachable(edges, ingress, target, guard):
    """Explicit switch BFS for a fixed immutable packet guard."""
    adjacency = defaultdict(list)
    for source, destination, required in edges:
        if guard is None or guard == required:
            adjacency[source].append(destination)
    seen = {ingress}
    pending = [ingress]
    while pending:
        for destination in adjacency[pending.pop()]:
            if destination not in seen:
                seen.add(destination)
                pending.append(destination)
    return target in seen


def guarded_routes(out):
    for hops in (8, 24, 64):
        target = hops
        for shape in ("chain", "fanout", "fanin"):
            spurs = 0 if shape == "chain" else 4 * hops
            spur_nodes = range(target + 1, target + 1 + spurs)
            if shape == "fanout":
                branch_rules = [(2, node, 0) for node in spur_nodes]
            elif shape == "fanin":
                branch_rules = [(node, target - 1, 0) for node in spur_nodes]
            else:
                branch_rules = []
            for variant, cut in (("open", None), ("early-cut", 1), ("late-cut", hops - 1)):
                # Switch 0 has one outgoing rule, guarded by class 0.
                # Class 1 packets cannot enter the chain, and no rule writes class.
                edges = [(i, i + 1, int(i == cut)) for i in range(hops)] + branch_rules
                incoming = sum(destination == target for _, destination, _ in edges)
                assert incoming > 0 and reachable(edges, 0, target, None)
                assert not reachable(edges, 0, target, 1)
                assert reachable(edges, 0, target, 0) == (cut is None)
                by_source = defaultdict(list)
                for source, destination, required in edges:
                    by_source[source].append(seq(atom("test", 1, required),
                                                 atom("set", 0, destination)))
                body = union(seq(atom("test", 0, source), union(rules))
                             for source, rules in by_source.items())
                query = seq(atom("test", 0, 0), ("star", body), atom("test", 0, target))
                name = f"guarded-{shape}-{hops}-{variant}"
                values = target + 1 + spurs
                yield dict(case=name, expected=cut is not None, fields=2, values=values,
                           shape=shape, hops=hops, variant=variant, cut_source=cut,
                           rules=len(edges), target=target, incoming_rules=incoming,
                           projected_reachable=True,
                           sha256=writepair(out, name, 2, values, query, ZERO))
