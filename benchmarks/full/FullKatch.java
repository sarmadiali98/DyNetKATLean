import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import nkpl.*;
import nkpl.NK$package;
import scala.collection.immutable.$colon$colon;
import scala.collection.immutable.Nil$;
import scala.collection.immutable.Set$;

/** Batch adapter for KATch's public equivalence entry point. */
public class FullKatch {
    @SuppressWarnings("unchecked")
    private static NK parse(String line) {
        var stack = new ArrayDeque<NK>();
        for (String token : line.split(" ")) {
            switch (token) {
                case "zero" -> stack.push(NK$package.Zero());
                case "one" -> stack.push(NK$package.One());
                case "dup" -> stack.push(Dup$.MODULE$);
                case "star" -> stack.push(Star.apply(stack.pop()));
                case "seq" -> {
                    var right = stack.pop();
                    var nil = (scala.collection.immutable.List<NK>) (Object) Nil$.MODULE$;
                    stack.push(Seq.apply(new $colon$colon<>(stack.pop(), new $colon$colon<>(right, nil))));
                }
                case "union" -> {
                    var right = stack.pop();
                    stack.push(Sum.apply(Set$.MODULE$.<NK>empty().incl(stack.pop()).incl(right)));
                }
                default -> {
                    var atom = token.split(":");
                    int field = Integer.parseInt(atom[1]), value = Integer.parseInt(atom[2]);
                    stack.push(switch (atom[0]) {
                        case "test" -> Test.apply(field, value);
                        case "not" -> TestNE.apply(field, value);
                        case "set" -> Mut.apply(field, value);
                        default -> throw new IllegalArgumentException(token);
                    });
                }
            }
        }
        if (stack.size() != 1) throw new IllegalArgumentException(line);
        return stack.pop();
    }

    public static void main(String[] args) throws Exception {
        var input = new BufferedReader(new InputStreamReader(System.in));
        for (String line; (line = input.readLine()) != null;) {
            var request = line.split("\t", 2);
            var policy = Files.readAllLines(Path.of(request[0]));
            for (int i = 0; i < Integer.parseInt(request[1]); i++) {
                NK$package.clearCaches();
                long parseStart = System.nanoTime();
                var p = parse(policy.get(2));
                var q = parse(policy.get(3));
                long start = System.nanoTime();
                boolean verdict = Bisim.bisim(p, q);
                long end = System.nanoTime();
                System.out.printf("%b,%d,%d%n", verdict, start - parseStart, end - start);
            }
            System.out.println("END");
            System.out.flush();
        }
    }
}
