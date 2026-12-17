// Native source validation only. No times from this driver are compared with Lean.
import java.io.*;
import java.util.concurrent.*;

public class NativeChecks {
    public static void main(String[] args) throws Exception {
        nkpl.Options.convertToKat_$eq(false);
        nkpl.Options.suppressOutput_$eq(true);
        var alarm = Executors.newSingleThreadScheduledExecutor(r -> {
            Thread t = new Thread(r);
            t.setDaemon(true);
            return t;
        });
        for (String path : args) {
            System.out.println("BEGIN " + path);
            System.out.flush();
            var timer = Boolean.getBoolean("unlimited") ? null : alarm.schedule(() -> Runtime.getRuntime().halt(124), Long.getLong("watchdogSeconds", 8L), TimeUnit.SECONDS);
            try {
                nkpl.Options.inputFile_$eq(path);
                nkpl.Runner.runTopLevel(path);
                System.out.println("PASS " + path);
            } catch (Throwable e) {
                System.out.println("FAIL " + path);
                e.printStackTrace();
            } finally {
                if (timer != null) timer.cancel(false);
                System.out.flush();
            }
        }
    }
}
